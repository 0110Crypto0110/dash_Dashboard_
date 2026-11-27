"""
Dashboard de sensores — Dash (Flask por baixo), acessível por PC, tablet e celular.

COMO FUNCIONA
  * Dados:     registrar(id_do_sensor, valor) é a ÚNICA porta de entrada. A fonte é escolhida na
               tela de configurações: simulação ou Arduino (porta serial).
  * Serial:    uma linha por leitura, em um destes formatos (veja arduino_exemplo.ino):
                   {"temp": 23.5, "turb": 45.2, "cond": 320}     JSON (recomendado)
                   temp=23.5,turb=45.2,cond=320                  pares chave=valor
                   23.5,45.2,320                                 posicional (ordem dos sensores)
               A chave é o "canal serial" de cada sensor (por padrão, o próprio id).
               Reconecta sozinho se o cabo for solto; dado antigo aparece esmaecido na tela.
  * Esferas:   desenhadas no NAVEGADOR (JavaScript), atualizadas a ~30 fps com suavização.
  * Alertas:   faixa de operação por sensor -> verde estático | amarelo piscando (mais rápido
               perto do limite) | vermelho piscando (fora da faixa).
  * Detalhe:   cada sensor começa só com a esfera e um espaço tracejado "+" ao lado. Tocar no
               espaço abre uma galeria com PRÉVIAS ao vivo (valor bruto, velocímetros, barra,
               semáforo, métricas, mini gráfico, erro, desvio, distribuição, eventos). O gráfico
               temporal tem um espaço grande e fixo embaixo. O espaço "+" pode ser minimizado ou
               ocultado (olho = modo apresentação). Reorganiza sozinho para tablet e celular.
  * Config:    cada sensor tem um editor na própria esfera (arraste limites, margem e escala).
  * Relatório: histórico em SQLite (dados_sensores.db), log de eventos, exportação CSV/JSON/ZIP.
  * Logo:      assets/logo.png (ou .svg/.jpg) substitui o círculo placeholder.

Instalar:  pip install "dash>=2.16" "dash-bootstrap-components>=1.5" plotly pyserial
Rodar:     python dashboard_sensores.py   ->  http://IP_DO_PC:8050
"""
import os
import io
import csv
import copy
import math
import json
import atexit
import queue
import re
import random
import socket
import sqlite3
import threading
import time
import zipfile
import collections
from datetime import datetime, timedelta

import dash
from dash import html, dcc, Input, Output, State, ctx, ALL
from dash.exceptions import PreventUpdate
import dash_bootstrap_components as dbc
import plotly.graph_objects as go
from plotly.subplots import make_subplots
from flask import jsonify

try:
    import serial
    import serial.tools.list_ports
except ImportError:          # pip install pyserial
    serial = None

VERSAO = '4.0'

try:
    BASE_DIR = os.path.dirname(os.path.abspath(__file__))
except NameError:               # rodando em notebook
    BASE_DIR = os.getcwd()
CONFIG_PATH = os.path.join(BASE_DIR, 'config_dashboard.json')
DB_PATH = os.path.join(BASE_DIR, 'dados_sensores.db')

# ============================================================
# 1. CONSTANTES
# ============================================================
NUM_PONTOS = 50              # pontos exibidos nos gráficos de detalhe
MAX_HISTORICO = 200          # pontos em memória por sensor
TAMANHO_ESFERA_DET = 'min(420px, 34vw)'
MARGEM_DETALHE = f'calc({TAMANHO_ESFERA_DET} + 40px)'

# piscar (segundos por ciclo) — mantenha igual ao JavaScript (avaliarJS)
PERIODO_LENTO = 1.6          # entrou na zona de alerta
PERIODO_RAPIDO = 0.25        # encostado no limite
PERIODO_VERMELHO = 0.6       # fora da faixa

TIPOS = {
    'temp':     {'rotulo': 'Temperatura',   'unidade': '°C',  'escala': (0.0, 50.0),   'op': (15.0, 32.0),
                 'cor_destaque': '#00d2ff', 'cor_secundaria': '#4dabf7'},
    'turb':     {'rotulo': 'Turbidez',      'unidade': 'NTU', 'escala': (0.0, 100.0),  'op': (10.0, 80.0),
                 'cor_destaque': '#f59f00', 'cor_secundaria': '#fcc419'},
    'cond':     {'rotulo': 'Condutividade', 'unidade': 'µS',  'escala': (0.0, 2000.0), 'op': (150.0, 1200.0),
                 'cor_destaque': '#e67700', 'cor_secundaria': '#fcc419'},
    'generico': {'rotulo': 'Genérico',      'unidade': '',    'escala': (0.0, 100.0),  'op': (20.0, 80.0),
                 'cor_destaque': '#845ef7', 'cor_secundaria': '#b197fc'},
}

STATUS_ROTULO = {'normal': 'Normal', 'atencao': 'Atenção', 'problema': 'Problema'}
STATUS_COR = {'normal': '#2ecc71', 'atencao': '#f1c40f', 'problema': '#e74c3c'}

# ---------- layout simples da tela de detalhe ----------
# A tela tem: uma grade de CARTÕES (começa só com a esfera + um espaço vazio "+") e, embaixo,
# o espaço fixo do GRÁFICO TEMPORAL. Tocar no espaço vazio abre a galeria de opções.
LARGURAS = [3, 4, 6, 12]               # colunas (de 12) no PC: pequeno, médio, grande, largura total
TAMANHOS = [(3, 'Pequeno'), (4, 'Médio'), (6, 'Grande'), (12, 'Largura total')]
MAX_CARDS = 12
FONTES = [('simulacao', 'Simulação (dados fictícios)'), ('arduino', 'Arduino (porta serial)')]
BAUDS = [9600, 19200, 38400, 57600, 115200, 230400]
GRAFICO_ESTILOS = [('area', 'Área'), ('linha', 'Linha'), ('barras', 'Barras'), ('pontos', 'Pontos')]

# representações desenhadas no navegador (JavaScript) -> classe do contêiner
HOST_CLASSES = {'esfera': 'gauge-host', 'kpi': 'kpi-host', 'barra': 'barra-host',
                'velocimetro': 'velo-host', 'semaforo': 'sema-host'}
HOME_TIPOS = tuple(HOST_CLASSES)        # o que cada sensor pode mostrar na tela inicial

WIDGETS = {
    'kpi':         {'rotulo': 'Valor bruto',             'icone': 'fa-hashtag',           'w': 4, 'estilos': None,
                    'desc': 'O número medido, grande e legível de longe.'},
    'esfera':      {'rotulo': 'Esfera',                  'icone': 'fa-gauge-high',        'w': 4, 'estilos': None,
                    'desc': 'Velocímetro circular com zonas e ponteiro.'},
    'velocimetro': {'rotulo': 'Velocímetro meia-lua',    'icone': 'fa-gauge',             'w': 4, 'estilos': None,
                    'desc': 'Mostrador clássico em meia-lua, com as zonas da faixa.'},
    'barra':       {'rotulo': 'Barra com zonas',         'icone': 'fa-bars-progress',     'w': 4, 'estilos': None,
                    'desc': 'Barra horizontal: verde, amarelo e vermelho.'},
    'semaforo':    {'rotulo': 'Semáforo',                'icone': 'fa-traffic-light',     'w': 4, 'estilos': None,
                    'desc': 'Uma luz grande com o status: normal, atenção ou problema.'},
    'metricas':    {'rotulo': 'Mínimo, máximo e média',  'icone': 'fa-list',              'w': 4, 'estilos': None,
                    'desc': 'Resumo numérico: mín., máx., média, status e faixa.'},
    'minigrafico': {'rotulo': 'Mini gráfico',            'icone': 'fa-wave-square',       'w': 4, 'estilos': None,
                    'desc': 'Tendência dos últimos instantes.'},
    'erro':        {'rotulo': 'Erro',                    'icone': 'fa-chart-column',      'w': 4,
                    'estilos': [('barras', 'Barras'), ('linha', 'Linha')],
                    'desc': 'Diferença entre o valor medido e o centro da faixa.'},
    'desvio':      {'rotulo': 'Desvio',                  'icone': 'fa-chart-line',        'w': 4,
                    'estilos': [('area', 'Área'), ('linha', 'Linha')],
                    'desc': 'Quanto o valor se afasta do centro (100 % = no limite).'},
    'histograma':  {'rotulo': 'Distribuição',            'icone': 'fa-chart-simple',      'w': 4, 'estilos': None,
                    'desc': 'Como os valores recentes se distribuem.'},
    'eventos':     {'rotulo': 'Eventos do sensor',       'icone': 'fa-clock-rotate-left', 'w': 4, 'estilos': None,
                    'desc': 'Últimas mudanças de status e alertas.'},
    # o gráfico temporal NÃO entra na galeria: tem espaço próprio, grande, embaixo da tela
    'grafico':     {'rotulo': 'Gráfico temporal',        'icone': 'fa-chart-area',        'w': 12,
                    'estilos': GRAFICO_ESTILOS, 'picker': False, 'desc': 'Valor ao longo do tempo.'},
}
PICKER_TIPOS = [t for t, m in WIDGETS.items() if m.get('picker', True)]
SEM_TITULO = ('esfera', 'kpi', 'velocimetro', 'barra', 'semaforo')     # já se explicam sozinhos


def _novo_wid(usados):
    n = 1
    while f'w{n}' in usados:
        n += 1
    return f'w{n}'


def _estilo_valido(tipo, estilo):
    estilos = WIDGETS[tipo]['estilos']
    if not estilos:
        return None
    validos = [v for v, _ in estilos]
    return estilo if estilo in validos else validos[0]


def grafico_padrao():
    return {'visivel': True, 'estilo': 'area'}


def sanear_grafico(d):
    d = d if isinstance(d, dict) else {}
    return {'visivel': bool(d.get('visivel', True)), 'estilo': _estilo_valido('grafico', d.get('estilo'))}


def layout_padrao():
    """Começa só com a esfera; o resto é escolhido tocando no espaço vazio."""
    return [{'id': 'w1', 'tipo': 'esfera', 'w': 4, 'estilo': None}]


def layout_e_padrao_antigo(lista):
    """Detecta o layout padrão da versão anterior (esfera, métricas, erro, gráfico, desvio) sem mudanças."""
    try:
        return ([x.get('tipo') for x in lista] == ['esfera', 'metricas', 'erro', 'grafico', 'desvio']
                and [x.get('w') for x in lista] == [4, 4, 4, 8, 4])
    except AttributeError:
        return False


def sanear_layout(lista):
    out, usados = [], set()
    for d in lista:
        if not isinstance(d, dict) or d.get('tipo') not in PICKER_TIPOS:
            continue
        wid = str(d.get('id') or '')
        if not wid or wid in usados:
            wid = _novo_wid(usados)
        usados.add(wid)
        meta = WIDGETS[d['tipo']]
        w = d.get('w')
        w = 6 if w == 8 else w                                # largura 2/3 da versão anterior
        w = int(w) if w in LARGURAS else meta['w']
        out.append({'id': wid, 'tipo': d['tipo'], 'w': w, 'estilo': _estilo_valido(d['tipo'], d.get('estilo'))})
    return out[:MAX_CARDS]


def operar_layout(layout, op, wid=None, tipo=None, w=None, estilo=None):
    """Aplica uma operação aos cartões e devolve a nova lista (a original não é alterada).
    op: adicionar | trocar | remover | esq | dir | tamanho | estilo | restaurar"""
    lay = [dict(x) for x in layout]
    if op == 'restaurar':
        return layout_padrao()
    if op == 'adicionar':
        if tipo not in PICKER_TIPOS or len(lay) >= MAX_CARDS:
            return lay
        lay.append({'id': _novo_wid({x['id'] for x in lay}), 'tipo': tipo, 'w': WIDGETS[tipo]['w'],
                    'estilo': _estilo_valido(tipo, None)})
        return lay
    i = next((k for k, x in enumerate(lay) if x['id'] == wid), None)
    if i is None:
        return lay
    if op == 'remover':
        lay.pop(i)
    elif op == 'esq' and i > 0:
        lay[i - 1], lay[i] = lay[i], lay[i - 1]
    elif op == 'dir' and i < len(lay) - 1:
        lay[i + 1], lay[i] = lay[i], lay[i + 1]
    elif op == 'tamanho' and w in LARGURAS:
        lay[i]['w'] = int(w)
    elif op == 'trocar' and tipo in PICKER_TIPOS and tipo != lay[i]['tipo']:
        lay[i]['tipo'] = tipo
        lay[i]['estilo'] = _estilo_valido(tipo, None)
    elif op == 'estilo':
        lay[i]['estilo'] = _estilo_valido(lay[i]['tipo'], estilo)
    return lay


def operar_grafico(g, op, estilo=None):
    """Espaço fixo do gráfico temporal: ocultar | mostrar | estilo."""
    g = dict(g)
    if op == 'ocultar':
        g['visivel'] = False
    elif op == 'mostrar':
        g['visivel'] = True
    elif op == 'estilo':
        g['estilo'] = _estilo_valido('grafico', estilo)
    return g

LOCK = threading.RLock()


# ============================================================
# 2. CONFIGURAÇÃO (persistida em JSON)
# ============================================================
def _num(v):
    try:
        if v is None or v == '':
            return None
        x = float(v)
        return x if math.isfinite(x) else None
    except (TypeError, ValueError):
        return None


def _proximo_id(usados):
    n = 1
    while f's{n}' in usados:
        n += 1
    return f's{n}'


def novo_sensor(tipo, sid=None, nome=None, usados=()):
    t = TIPOS[tipo]
    sid = sid or _proximo_id(set(usados))
    return {
        'id': sid,
        'nome': nome or t['rotulo'],
        'tipo': tipo,
        'unidade': t['unidade'],
        'escala_min': t['escala'][0], 'escala_max': t['escala'][1],
        'op_min': t['op'][0], 'op_max': t['op'][1],
        'margem_pct': 20.0,           # zona de alerta = % da largura da faixa de operação
        'visivel': True,
        'canal': sid,                 # nome da leitura na serial (ex.: "temp" em {"temp": 23.5})
        'home_tipo': 'esfera',        # representação na tela inicial: esfera | kpi | barra
        'layout': layout_padrao(),    # cartões da tela de detalhe (começa só com a esfera)
        'grafico': grafico_padrao(),  # espaço fixo do gráfico temporal (embaixo)
    }


def validar_sensor(s):
    erros = []
    if not str(s.get('nome', '')).strip():
        erros.append('o nome não pode ficar vazio')
    if not s['escala_min'] < s['escala_max']:
        erros.append('na escala, o mínimo deve ser menor que o máximo')
    if not s['op_min'] < s['op_max']:
        erros.append('na faixa de operação, o limite inferior deve ser menor que o superior')
    if not (s['escala_min'] <= s['op_min'] and s['op_max'] <= s['escala_max']):
        erros.append('a faixa de operação deve ficar dentro da escala')
    if not 0 < s['margem_pct'] <= 50:
        erros.append('a margem de alerta deve estar entre 0 e 50 %')
    if not re.fullmatch(r'[A-Za-z_][\w\-]*', str(s.get('canal') or 'x')):
        erros.append('o canal serial deve começar com letra e ter só letras, números, _ ou -')
    return erros


GLOBAIS = (  # chave, rótulo, mínimo, máximo, converte
    ('intervalo_ms', 'Taxa de atualização (ms)', 50, 5000),
    ('tamanho_esfera', 'Tamanho máximo na tela inicial (px)', 160, 600),
    ('gravacao_s', 'Intervalo de gravação (s)', 0.25, 3600),
    ('retencao_dias', 'Retenção do histórico (dias, 0 = sem limite)', 0, 3650),
)


def config_padrao():
    return {
        'intervalo_ms': 250,
        'tamanho_esfera': 420,
        'mostrar_logo': True,
        'mostrar_nomes': True,
        'gravacao_s': 5,             # grava no máximo 1 amostra a cada N segundos por sensor
        'retencao_dias': 30,         # apaga leituras/eventos mais antigos que isso (0 = nunca)
        'fonte': 'simulacao',        # simulacao | arduino
        'serial_porta': 'auto',      # 'auto' = detecta o Arduino; ou COM3, /dev/ttyUSB0...
        'serial_baud': 115200,
        'sensores': [novo_sensor('temp', sid='temp'),
                     novo_sensor('turb', sid='turb'),
                     novo_sensor('cond', sid='cond')],
    }


def sanear_sensor(d, usados):
    tipo = d.get('tipo') if d.get('tipo') in TIPOS else 'generico'
    sid = str(d.get('id') or '')
    if not sid or sid in usados:
        sid = _proximo_id(usados)
    s = novo_sensor(tipo, sid=sid)
    for k in ('nome', 'unidade'):
        if isinstance(d.get(k), str):
            s[k] = d[k]
    for k in ('escala_min', 'escala_max', 'op_min', 'op_max', 'margem_pct'):
        x = _num(d.get(k))
        if x is not None:
            s[k] = x
    s['visivel'] = bool(d.get('visivel', True))
    canal = str(d.get('canal') or sid).strip()
    s['canal'] = canal or sid
    s['home_tipo'] = d.get('home_tipo') if d.get('home_tipo') in HOME_TIPOS else 'esfera'
    lay = d.get('layout')
    if isinstance(lay, list) and layout_e_padrao_antigo(lay):
        s['layout'], s['grafico'] = layout_padrao(), grafico_padrao()     # padrão antigo, sem mudanças
    elif isinstance(lay, list):
        s['layout'] = sanear_layout(lay)
        if isinstance(d.get('grafico'), dict):
            s['grafico'] = sanear_grafico(d['grafico'])
        else:                                                              # layout de versão anterior
            item = next((x for x in lay if isinstance(x, dict) and x.get('tipo') == 'grafico'), None)
            s['grafico'] = sanear_grafico({'visivel': item is not None, 'estilo': (item or {}).get('estilo')})
    else:
        s['layout'], s['grafico'] = layout_padrao(), grafico_padrao()
    if validar_sensor(s):                       # arquivo editado à mão e inválido
        extras = {k: s[k] for k in ('home_tipo', 'layout', 'grafico')}
        s = novo_sensor(tipo, sid=sid, nome=s['nome'])
        s.update(extras)
    return s


def carregar_config():
    cfg = config_padrao()
    try:
        with open(CONFIG_PATH, 'r', encoding='utf-8') as f:
            dados = json.load(f)
    except (OSError, ValueError):
        return cfg
    if not isinstance(dados, dict):
        return cfg
    for k, _rot, lo, hi in GLOBAIS:
        x = _num(dados.get(k))
        if x is not None and lo <= x <= hi:
            cfg[k] = x if k in ('gravacao_s',) else int(x)
    for k in ('mostrar_logo', 'mostrar_nomes'):
        if isinstance(dados.get(k), bool):
            cfg[k] = dados[k]
    if dados.get('fonte') in dict(FONTES):
        cfg['fonte'] = dados['fonte']
    if isinstance(dados.get('serial_porta'), str) and dados['serial_porta'].strip():
        cfg['serial_porta'] = dados['serial_porta'].strip()
    if dados.get('serial_baud') in BAUDS:
        cfg['serial_baud'] = int(dados['serial_baud'])
    if isinstance(dados.get('sensores'), list):
        usados, lista = set(), []
        for d in dados['sensores']:
            if isinstance(d, dict):
                s = sanear_sensor(d, usados)
                usados.add(s['id'])
                lista.append(s)
        cfg['sensores'] = lista
    return cfg


def salvar_config():
    try:
        tmp = CONFIG_PATH + '.tmp'
        with LOCK:
            with open(tmp, 'w', encoding='utf-8') as f:
                json.dump(CONFIG, f, ensure_ascii=False, indent=2)
        os.replace(tmp, CONFIG_PATH)
    except OSError as e:
        print('Aviso: não foi possível salvar a configuração:', e)


CONFIG = carregar_config()

ROTULOS_CAMPOS = {
    'nome': 'nome', 'tipo': 'tipo', 'unidade': 'unidade', 'escala_min': 'escala mínima',
    'escala_max': 'escala máxima', 'op_min': 'limite inferior', 'op_max': 'limite superior',
    'margem_pct': 'margem de alerta (%)', 'visivel': 'visível', 'canal': 'canal serial',
    'home_tipo': 'representação na tela inicial',
}


def diferencas_config(antes, depois):
    """Lista de (sensor_id|None, texto) descrevendo o que mudou entre duas configurações."""
    out = []
    for k, rot, _lo, _hi in GLOBAIS:
        if antes.get(k) != depois.get(k):
            out.append((None, f'{rot}: {antes.get(k)} → {depois.get(k)}'))
    for k, rot in (('mostrar_logo', 'Mostrar logo'), ('mostrar_nomes', 'Mostrar nomes'),
                   ('fonte', 'Fonte dos dados'), ('serial_porta', 'Porta serial'),
                   ('serial_baud', 'Velocidade serial (baud)')):
        if antes.get(k) != depois.get(k):
            out.append((None, f'{rot}: {antes.get(k)} → {depois.get(k)}'))
    a = {s['id']: s for s in antes['sensores']}
    d = {s['id']: s for s in depois['sensores']}
    for sid, s in d.items():
        if sid not in a:
            out.append((sid, f"Sensor adicionado: {s['nome']} ({TIPOS[s['tipo']]['rotulo']})"))
            continue
        for k, rot in ROTULOS_CAMPOS.items():
            if a[sid].get(k) != s.get(k):
                out.append((sid, f"{s['nome']}: {rot} {a[sid].get(k)} → {s.get(k)}"))
    for sid, s in a.items():
        if sid not in d:
            out.append((sid, f"Sensor removido: {s['nome']}"))
    ordem_a = [i for i in a if i in d]
    ordem_d = [i for i in d if i in a]
    if ordem_a != ordem_d:
        out.append((None, 'Ordem dos sensores alterada'))
    return out


# ============================================================
# 3. HISTÓRICO EM DISCO (SQLite): leituras, eventos, configurações
# ============================================================
FILA = queue.Queue()          # itens a gravar: ('l', ...) leitura | ('e', ...) evento | ('c', ...) config
_DB_LOCK = threading.Lock()
_DB_INICIADOS = set()

ESQUEMA = '''
CREATE TABLE IF NOT EXISTS leituras (
    ts REAL NOT NULL, sensor_id TEXT NOT NULL, valor REAL NOT NULL, status TEXT, fonte TEXT);
CREATE INDEX IF NOT EXISTS ix_leituras ON leituras (sensor_id, ts);
CREATE TABLE IF NOT EXISTS eventos (
    id INTEGER PRIMARY KEY AUTOINCREMENT, ts REAL NOT NULL, sensor_id TEXT, tipo TEXT NOT NULL, detalhe TEXT);
CREATE INDEX IF NOT EXISTS ix_eventos ON eventos (ts);
CREATE TABLE IF NOT EXISTS configuracoes (
    id INTEGER PRIMARY KEY AUTOINCREMENT, ts REAL NOT NULL, motivo TEXT, config TEXT NOT NULL);
'''


def _conectar():
    con = sqlite3.connect(DB_PATH, timeout=15)
    if DB_PATH not in _DB_INICIADOS:
        con.execute('PRAGMA journal_mode=WAL')
        con.executescript(ESQUEMA)
        con.commit()
        _DB_INICIADOS.add(DB_PATH)
    con.execute('PRAGMA synchronous=NORMAL')
    return con


def log_evento(tipo, detalhe, sid=None):
    FILA.put(('e', time.time(), sid, tipo, detalhe))


def registrar_config_historico(motivo):
    with LOCK:
        texto = json.dumps(CONFIG, ensure_ascii=False)
    FILA.put(('c', time.time(), motivo, texto))


def _drenar_fila():
    itens = []
    try:
        while True:
            itens.append(FILA.get_nowait())
    except queue.Empty:
        pass
    if not itens:
        return 0
    leit = [i[1:] for i in itens if i[0] == 'l']
    evs = [i[1:] for i in itens if i[0] == 'e']
    cfgs = [i[1:] for i in itens if i[0] == 'c']
    try:
        with _DB_LOCK:
            con = _conectar()
            try:
                if leit:
                    con.executemany('INSERT INTO leituras (ts, sensor_id, valor, status, fonte) VALUES (?,?,?,?,?)', leit)
                if evs:
                    con.executemany('INSERT INTO eventos (ts, sensor_id, tipo, detalhe) VALUES (?,?,?,?)', evs)
                if cfgs:
                    con.executemany('INSERT INTO configuracoes (ts, motivo, config) VALUES (?,?,?)', cfgs)
                con.commit()
            finally:
                con.close()
    except sqlite3.Error as e:
        print('Aviso: falha ao gravar o histórico:', e)
    return len(itens)


def purgar_antigos(dias):
    if not dias or dias <= 0:
        return
    limite = time.time() - dias * 86400
    try:
        with _DB_LOCK:
            con = _conectar()
            try:
                con.execute('DELETE FROM leituras WHERE ts < ?', (limite,))
                con.execute('DELETE FROM eventos WHERE ts < ?', (limite,))
                con.commit()
            finally:
                con.close()
    except sqlite3.Error as e:
        print('Aviso: falha ao limpar o histórico antigo:', e)


def limpar_historico():
    """Apaga leituras e eventos (mantém o histórico de configurações)."""
    with _DB_LOCK:
        con = _conectar()
        try:
            n1 = con.execute('SELECT COUNT(*) FROM leituras').fetchone()[0]
            n2 = con.execute('SELECT COUNT(*) FROM eventos').fetchone()[0]
            con.execute('DELETE FROM leituras')
            con.execute('DELETE FROM eventos')
            con.commit()
        finally:
            con.close()
    log_evento('dados', f'Histórico apagado manualmente ({n1} leituras e {n2} eventos)')
    return n1, n2


def _loop_gravacao():
    ultimo_purgo = 0.0
    while True:
        time.sleep(2)
        _drenar_fila()
        if time.time() - ultimo_purgo > 3600:
            purgar_antigos(CONFIG.get('retencao_dias', 0))
            ultimo_purgo = time.time()


atexit.register(_drenar_fila)       # não perde as últimas amostras ao fechar

# ============================================================
# 4. CAMADA DE DADOS EM TEMPO REAL  (simulador ou Arduino pela serial)
# ============================================================
LEITURAS = {}      # id -> {'valor': float, 'ultima': datetime|None}
HISTORICOS = {}    # id -> deque([{'t': datetime, 'v': float}])
_SIM = {}          # estado interno do simulador
_ULT_GRAV = {}     # id -> instante da última amostra gravada
_STATUS_CONF = {}  # id -> confirmação de mudança de status (evita log repetido)

# estado da conexão serial (mostrado na tela de configurações e no selo da tela inicial)
SERIAL_ESTADO = {'conectado': False, 'porta': '', 'erro': '', 'linhas_ok': 0, 'linhas_ruins': 0}
SERIAL_LOG = collections.deque(maxlen=40)       # (ts, linha, ok)


def garantir_runtime():
    """Cria/remove estruturas de leitura conforme os sensores configurados."""
    with LOCK:
        ids = {s['id'] for s in CONFIG['sensores']}
        for s in CONFIG['sensores']:
            LEITURAS.setdefault(s['id'], {'valor': (s['op_min'] + s['op_max']) / 2, 'ultima': None})
            HISTORICOS.setdefault(s['id'], collections.deque(maxlen=MAX_HISTORICO))
        for k in list(LEITURAS):
            if k not in ids:
                for d in (LEITURAS, HISTORICOS, _SIM, _ULT_GRAV, _STATUS_CONF):
                    d.pop(k, None)


garantir_runtime()


def _buscar(sid):
    for s in CONFIG['sensores']:
        if s['id'] == sid:
            return s
    return None


def avaliar(valor, s):
    """Retorna (status, periodo_do_piscar). status: 'normal' | 'atencao' | 'problema'."""
    lo, hi = s['op_min'], s['op_max']
    if valor < lo or valor > hi:
        return 'problema', PERIODO_VERMELHO
    margem = (hi - lo) * s['margem_pct'] / 100.0
    dist = min(valor - lo, hi - valor)          # distância ao limite mais próximo
    if margem > 0 and dist < margem:
        prox = 1.0 - dist / margem              # 0 = entrando na zona, 1 = no limite
        return 'atencao', PERIODO_LENTO + (PERIODO_RAPIDO - PERIODO_LENTO) * prox
    return 'normal', 1.0


def registrar(sid, valor):
    """Grava uma leitura (única porta de entrada). Ids fora da configuração são ignorados."""
    agora = datetime.now()
    ts = agora.timestamp()
    with LOCK:
        s = _buscar(sid)
        if s is None:
            return
        valor = float(valor)
        LEITURAS[sid]['valor'] = valor
        LEITURAS[sid]['ultima'] = agora
        HISTORICOS[sid].append({'t': agora, 'v': valor})
        status, _ = avaliar(valor, s)

        # amostragem para o disco (a fonte — simulacao | arduino — vai junto de cada leitura)
        if ts - _ULT_GRAV.get(sid, 0.0) >= CONFIG['gravacao_s']:
            _ULT_GRAV[sid] = ts
            FILA.put(('l', ts, sid, valor, status, CONFIG['fonte']))

        # log de mudança de status (confirmada por 3 leituras seguidas)
        c = _STATUS_CONF.setdefault(sid, {'atual': status, 'cand': None, 'n': 0})
        if status == c['atual']:
            c['cand'], c['n'] = None, 0
        else:
            if status == c['cand']:
                c['n'] += 1
            else:
                c['cand'], c['n'] = status, 1
            if c['n'] >= 3:
                antes = c['atual']
                c.update(atual=status, cand=None, n=0)
                un = f" {s['unidade']}" if s['unidade'] else ''
                FILA.put(('e', ts, sid, 'status',
                          f"{STATUS_ROTULO[antes]} → {STATUS_ROTULO[status]} (valor {valor:.2f}{un})"))


def snapshot(sid, com_historico=False):
    with LOCK:
        s = _buscar(sid)
        if s is None:
            return None
        d = dict(s)
        d['valor'] = LEITURAS[sid]['valor']
        d['ultima'] = LEITURAS[sid]['ultima']
        if com_historico:
            d['hist'] = list(HISTORICOS[sid])
    return d


def estatisticas(sid):
    with LOCK:
        vals = [p['v'] for p in HISTORICOS.get(sid, [])]
    if not vals:
        return None
    return min(vals), max(vals), sum(vals) / len(vals)


def estado_atual():
    """Tudo o que o navegador precisa para desenhar esferas, valores grandes e barras."""
    agora = time.time()
    with LOCK:
        itens = [(dict(s), LEITURAS[s['id']]['valor'], LEITURAS[s['id']]['ultima']) for s in CONFIG['sensores']]
        intervalo = CONFIG['intervalo_ms']
        fonte = CONFIG['fonte']
        ser = dict(SERIAL_ESTADO)
    limite_velho = max(5.0, 20 * intervalo / 1000.0)
    sensores = {}
    for s, v, ult in itens:
        status, periodo = avaliar(v, s)
        faixa = s['escala_max'] - s['escala_min']

        def pos(x, s=s, faixa=faixa):
            return max(0.0, min(1.0, (x - s['escala_min']) / faixa))
        # com o Arduino, dado antigo (cabo solto, sketch parado) aparece esmaecido
        velho = fonte == 'arduino' and (ult is None or agora - ult.timestamp() > limite_velho)
        sensores[s['id']] = {
            'nome': s['nome'], 'tipo': s['tipo'], 'unidade': s['unidade'], 'valor': v,
            'pct': pos(v), 'pct_op_min': pos(s['op_min']), 'pct_op_max': pos(s['op_max']),
            'op_min': s['op_min'], 'op_max': s['op_max'], 'escala_min': s['escala_min'],
            'escala_max': s['escala_max'], 'margem_pct': s['margem_pct'],
            'status': status, 'periodo': periodo, 'velho': bool(velho),
        }
    return {'intervalo_ms': intervalo, 'fonte': fonte,
            'serial': {'conectado': ser['conectado'], 'porta': ser['porta']}, 'sensores': sensores}


# ---------- fonte: SIMULADOR ----------
def _leitura_sim(s, dt):
    c = (s['op_min'] + s['op_max']) / 2
    e = _SIM.setdefault(s['id'], {'valor': c, 'alvo': c})
    faixa = s['escala_max'] - s['escala_min']
    if random.random() < 0.02 * (dt / 0.5):
        amp = faixa * 0.15
        e['alvo'] = max(s['escala_min'] + amp, min(s['escala_max'] - amp,
                        e['alvo'] + random.uniform(-amp, amp)))
    k = min(1.0, 0.05 * (dt / 0.5))
    e['valor'] += (e['alvo'] - e['valor']) * k + faixa * 0.008 * random.gauss(0, 1) * math.sqrt(dt / 0.5)
    e['valor'] = max(s['escala_min'], min(s['escala_max'], e['valor']))
    return e['valor']


# ---------- fonte: ARDUINO (serial) ----------
_RE_NUM = re.compile(r'^-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?$')
_RE_PAR = re.compile(r'([A-Za-z_][\w\-]*)\s*[=:]\s*(-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)')


def interpretar_linha(linha, sensores):
    """Converte uma linha da serial em leituras.
    Formatos: JSON {"temp":23.5,...} | pares temp=23.5,turb=45 | posicional 23.5,45,320.
    A chave é o 'canal serial' de cada sensor (por padrão, o id). Retorna (leituras, ignorados, erro)."""
    linha = linha.strip()
    if not linha:
        return {}, [], 'linha vazia'
    canais = {}
    for s in sensores:
        canais[s['id'].lower()] = s['id']
        canais[str(s.get('canal') or s['id']).lower()] = s['id']

    pares = None
    if linha.startswith('{'):
        try:
            obj = json.loads(linha)
        except ValueError:
            return {}, [], 'JSON inválido'
        if not isinstance(obj, dict):
            return {}, [], 'JSON não é um objeto'
        pares = [(str(k), v) for k, v in obj.items()]
    elif _RE_PAR.search(linha):
        pares = _RE_PAR.findall(linha)
    if pares is not None:
        leit, ign = {}, []
        for k, v in pares:
            sid = canais.get(k.lower())
            if sid is None:
                ign.append(k)
                continue
            x = None if isinstance(v, bool) else _num(v)
            if x is not None:
                leit[sid] = x
        return leit, ign, (None if leit else 'nenhum canal reconhecido')

    partes = [p for p in re.split(r'[,;\s]+', linha) if p]
    if partes and all(_RE_NUM.match(p) for p in partes):
        leit = {s['id']: float(p) for s, p in zip(sensores, partes)}
        ign = [f'coluna {i + 1}' for i in range(len(sensores), len(partes))]
        return leit, ign, None
    return {}, [], 'formato não reconhecido'


def _serial_set(**kw):
    with LOCK:
        SERIAL_ESTADO.update(kw)


def listar_portas():
    if serial is None:
        return []
    try:
        return [(p.device, p.description or '') for p in serial.tools.list_ports.comports()]
    except Exception:
        return []


def _detectar_porta():
    """Primeira porta que parece um Arduino (ou clone CH340/CP210x/FTDI); senão, a primeira porta."""
    if serial is None:
        return None
    try:
        portas = list(serial.tools.list_ports.comports())
    except Exception:
        return None
    pref = ('arduino', 'ch340', 'ch341', 'cp210', 'ftdi', 'usb serial', 'usb-serial', 'wch')
    for p in portas:
        txt = f'{p.description} {p.manufacturer} {p.product}'.lower()
        if p.vid == 0x2341 or any(k in txt for k in pref):
            return p.device
    return portas[0].device if portas else None


def _fechar(ser):
    try:
        ser.close()
    except Exception:
        pass


def processar_linha_serial(linha, sensores):
    """Interpreta, registra e contabiliza uma linha recebida. Retorna True se havia leitura válida."""
    leit, _ign, erro = interpretar_linha(linha, sensores)
    ok = bool(leit)
    with LOCK:
        SERIAL_LOG.append((time.time(), linha, ok))
        SERIAL_ESTADO['linhas_ok' if ok else 'linhas_ruins'] += 1
        ruins = SERIAL_ESTADO['linhas_ruins']
    for sid, v in leit.items():
        registrar(sid, v)
    if not ok and (ruins == 1 or ruins % 50 == 0):       # não inunda o log de eventos
        log_evento('serial', f'Linha inválida ({erro}): {linha[:80]}')
    return ok


def _loop_aquisicao():
    """Uma única thread: simulador OU Arduino, conforme CONFIG['fonte'] (troca sem reiniciar)."""
    ser, usado, tentativa = None, None, 0.0
    ultimo_dado, sem_dados_logado = time.time(), False
    while True:
        with LOCK:
            fonte, porta_cfg, baud = CONFIG['fonte'], CONFIG['serial_porta'], CONFIG['serial_baud']
            dt = CONFIG['intervalo_ms'] / 1000.0
            sensores = [dict(s) for s in CONFIG['sensores']]

        if fonte != 'arduino':
            if ser is not None:
                _fechar(ser)
                ser = None
                _serial_set(conectado=False, porta='', erro='')
            for s in sensores:
                registrar(s['id'], _leitura_sim(s, dt))
            time.sleep(dt)
            continue

        if serial is None:
            _serial_set(conectado=False, erro='pyserial não instalado (pip install pyserial)')
            time.sleep(1)
            continue
        if ser is not None and usado != (porta_cfg, baud):      # porta/velocidade mudaram
            _fechar(ser)
            ser = None
        if ser is None:
            if time.time() - tentativa < 3:
                time.sleep(0.2)
                continue
            tentativa = time.time()
            porta = _detectar_porta() if porta_cfg == 'auto' else porta_cfg
            if not porta:
                _serial_set(conectado=False, porta='', erro='nenhuma porta serial encontrada')
                continue
            try:
                ser = serial.Serial(porta, baud, timeout=1)
                time.sleep(2.0)                    # o Arduino reinicia ao abrir a porta
                ser.reset_input_buffer()
                usado = (porta_cfg, baud)
                _serial_set(conectado=True, porta=porta, erro='')
                log_evento('serial', f'Conectado a {porta} ({baud} baud)')
                ultimo_dado, sem_dados_logado = time.time(), False
            except (serial.SerialException, OSError, ValueError) as e:
                ser = None
                _serial_set(conectado=False, porta=porta, erro=str(e))
                continue

        try:
            bruto = ser.readline()
        except (serial.SerialException, OSError) as e:
            _fechar(ser)
            ser = None
            _serial_set(conectado=False, erro=f'desconectado: {e}')
            log_evento('serial', 'Arduino desconectado (cabo solto ou porta fechada)')
            continue

        linha = bruto.decode('utf-8', errors='ignore').strip()
        if not linha:                                         # timeout sem dados
            if time.time() - ultimo_dado > 10 and not sem_dados_logado:
                sem_dados_logado = True
                log_evento('serial', 'Sem dados do Arduino há mais de 10 s')
            continue
        ultimo_dado, sem_dados_logado = time.time(), False
        processar_linha_serial(linha, sensores)


def iniciar_aquisicao():
    log_evento('sistema', f"Aplicação iniciada (fonte dos dados: {CONFIG['fonte']})")
    registrar_config_historico('início')
    threading.Thread(target=_loop_gravacao, daemon=True, name='gravacao').start()
    threading.Thread(target=_loop_aquisicao, daemon=True, name='aquisicao').start()


# ============================================================
# 5. RELATÓRIO: consultas, resumo, metadados e exportação
# ============================================================
BUCKETS = [1, 2, 5, 10, 15, 30, 60, 120, 300, 600, 900, 1800, 3600, 7200, 14400, 21600, 43200, 86400]
PERIODOS = {'15m': 900, '1h': 3600, '6h': 21600, '24h': 86400, '7d': 604800}
RESOLUCOES = {'auto': None, 'bruto': 0, '1min': 60, '5min': 300, '15min': 900, '1h': 3600}


def fmt_ts(ts):
    return datetime.fromtimestamp(ts).strftime('%Y-%m-%d %H:%M:%S')


def iso_ts(ts):
    return datetime.fromtimestamp(ts).astimezone().isoformat(timespec='milliseconds')


def _parse_local(texto):
    try:
        return datetime.fromisoformat(str(texto)).timestamp()
    except (TypeError, ValueError):
        return None


def janela(periodo, ini=None, fim=None):
    agora = time.time()
    if periodo in PERIODOS:
        return agora - PERIODOS[periodo], agora
    if periodo == 'custom':
        t0, t1 = _parse_local(ini), _parse_local(fim)
        if t0 is not None and t1 is not None and t0 < t1:
            return t0, t1
        return agora - 3600, agora
    with _DB_LOCK:                                   # 'tudo'
        con = _conectar()
        try:
            r = con.execute('SELECT MIN(ts) FROM leituras').fetchone()[0]
        finally:
            con.close()
    return (r if r else agora - 3600), agora


def bucket_auto(t0, t1, max_pontos=1500):
    span = max(1.0, t1 - t0)
    if span / max(CONFIG['gravacao_s'], 0.001) <= max_pontos:
        return 0
    alvo = span / max_pontos
    return next((b for b in BUCKETS if b >= alvo), BUCKETS[-1])


def _marcas(ids):
    return ','.join('?' * len(ids))


def consultar_series(ids, t0, t1, bucket):
    """{sid: [(ts, media, minimo, maximo, n)]}  (bucket=0 -> leituras brutas)."""
    out = {sid: [] for sid in ids}
    if not ids:
        return out
    with _DB_LOCK:
        con = _conectar()
        try:
            for sid in ids:
                if bucket:
                    q = ('SELECT CAST(ts / ? AS INTEGER) * ?, AVG(valor), MIN(valor), MAX(valor), COUNT(*) '
                         'FROM leituras WHERE sensor_id = ? AND ts BETWEEN ? AND ? '
                         'GROUP BY CAST(ts / ? AS INTEGER) ORDER BY 1')
                    out[sid] = con.execute(q, (bucket, bucket, sid, t0, t1, bucket)).fetchall()
                else:
                    q = ('SELECT ts, valor, valor, valor, 1 FROM leituras '
                         'WHERE sensor_id = ? AND ts BETWEEN ? AND ? ORDER BY ts')
                    out[sid] = con.execute(q, (sid, t0, t1)).fetchall()
        finally:
            con.close()
    return out


def linhas_brutas(ids, t0, t1):
    if not ids:
        return []
    with _DB_LOCK:
        con = _conectar()
        try:
            q = (f'SELECT ts, sensor_id, valor, status, fonte FROM leituras '
                 f'WHERE sensor_id IN ({_marcas(ids)}) AND ts BETWEEN ? AND ? ORDER BY ts, sensor_id')
            return con.execute(q, (*ids, t0, t1)).fetchall()
        finally:
            con.close()


def consultar_resumo(ids, t0, t1):
    res = {}
    if not ids:
        return res
    with _DB_LOCK:
        con = _conectar()
        try:
            q = (f'SELECT sensor_id, COUNT(*), MIN(valor), MAX(valor), AVG(valor), AVG(valor * valor), '
                 f'MIN(ts), MAX(ts) FROM leituras WHERE sensor_id IN ({_marcas(ids)}) AND ts BETWEEN ? AND ? '
                 f'GROUP BY sensor_id')
            for sid, n, mn, mx, md, md2, a, b in con.execute(q, (*ids, t0, t1)):
                var = max(0.0, (md2 or 0) - (md or 0) ** 2)
                res[sid] = {'n': n, 'min': mn, 'max': mx, 'media': md, 'desvio': math.sqrt(var),
                            'primeira': a, 'ultima': b, 'status': {}}
            q = (f'SELECT sensor_id, status, COUNT(*) FROM leituras WHERE sensor_id IN ({_marcas(ids)}) '
                 f'AND ts BETWEEN ? AND ? GROUP BY sensor_id, status')
            for sid, st, n in con.execute(q, (*ids, t0, t1)):
                if sid in res:
                    res[sid]['status'][st or '?'] = n
        finally:
            con.close()
    return res


def consultar_eventos(ids, t0, t1, limite=None):
    """Eventos dos sensores escolhidos + eventos gerais (sistema, configuração)."""
    with _DB_LOCK:
        con = _conectar()
        try:
            filtro = f'(sensor_id IN ({_marcas(ids)}) OR sensor_id IS NULL)' if ids else 'sensor_id IS NULL'
            q = f'SELECT ts, sensor_id, tipo, detalhe FROM eventos WHERE {filtro} AND ts BETWEEN ? AND ? ORDER BY ts DESC'
            if limite:
                q += f' LIMIT {int(limite)}'
            return con.execute(q, (*ids, t0, t1)).fetchall()
        finally:
            con.close()


def consultar_configuracoes(t0, t1):
    """Configurações em vigor no período: a vigente no início + as alteradas durante."""
    with _DB_LOCK:
        con = _conectar()
        try:
            antes = con.execute('SELECT ts, motivo, config FROM configuracoes WHERE ts < ? ORDER BY ts DESC LIMIT 1',
                                (t0,)).fetchall()
            dentro = con.execute('SELECT ts, motivo, config FROM configuracoes WHERE ts BETWEEN ? AND ? ORDER BY ts',
                                 (t0, t1)).fetchall()
        finally:
            con.close()
    out = []
    for ts, motivo, texto in antes + dentro:
        try:
            out.append({'ts': ts, 'quando': iso_ts(ts), 'motivo': motivo, 'config': json.loads(texto)})
        except ValueError:
            continue
    return out


def fontes_no_periodo(ids, t0, t1):
    if not ids:
        return []
    with _DB_LOCK:
        con = _conectar()
        try:
            q = (f'SELECT DISTINCT fonte FROM leituras WHERE sensor_id IN ({_marcas(ids)}) AND ts BETWEEN ? AND ?')
            return sorted(r[0] for r in con.execute(q, (*ids, t0, t1)) if r[0])
        finally:
            con.close()


def montar_metadados(ids, t0, t1, bucket, resumo):
    with LOCK:
        sensores = [dict(s) for s in CONFIG['sensores'] if s['id'] in ids]
        gravacao = CONFIG['gravacao_s']
        fonte = CONFIG['fonte']
    return {
        'gerado_em': iso_ts(time.time()),
        'aplicacao': 'Dashboard de sensores', 'versao': VERSAO,
        'servidor': socket.gethostname(),
        'fuso_horario': time.strftime('%z'),
        'periodo': {'inicio': iso_ts(t0), 'fim': iso_ts(t1)},
        'resolucao': 'bruto (leituras gravadas)' if not bucket else f'média por {bucket} s',
        'intervalo_de_gravacao_s': gravacao,
        'fonte_atual_dos_dados': fonte,
        'fontes_no_periodo': fontes_no_periodo(ids, t0, t1),
        'sensores': [{
            'id': s['id'], 'nome': s['nome'], 'tipo': TIPOS[s['tipo']]['rotulo'], 'unidade': s['unidade'],
            'escala': [s['escala_min'], s['escala_max']],
            'faixa_de_operacao': [s['op_min'], s['op_max']], 'margem_de_alerta_pct': s['margem_pct'],
            'amostras_no_periodo': resumo.get(s['id'], {}).get('n', 0),
        } for s in sensores],
        'colunas': {
            'timestamp_iso': 'data/hora local com fuso (ISO 8601)',
            'ts_epoch': 'segundos desde 1970-01-01 UTC',
            'status': 'normal | atencao | problema, calculado com a faixa vigente na gravação',
            'fonte': 'simulacao | arduino',
        },
    }


def _nome_unidade(sid):
    with LOCK:
        s = _buscar(sid)
    return (s['nome'], s['unidade']) if s else ('(sensor removido)', '')


def gerar_csv_leituras(ids, t0, t1, bucket):
    buf = io.StringIO()
    w = csv.writer(buf)
    if bucket:
        w.writerow(['timestamp_iso', 'ts_epoch', 'sensor_id', 'sensor', 'unidade',
                    'media', 'minimo', 'maximo', 'amostras'])
        series = consultar_series(ids, t0, t1, bucket)
        linhas = sorted(((p[0], sid, p) for sid, pts in series.items() for p in pts), key=lambda x: (x[0], x[1]))
        for ts, sid, p in linhas:
            nome, un = _nome_unidade(sid)
            w.writerow([iso_ts(ts), f'{ts:.3f}', sid, nome, un, p[1], p[2], p[3], p[4]])
    else:
        w.writerow(['timestamp_iso', 'ts_epoch', 'sensor_id', 'sensor', 'unidade', 'valor', 'status', 'fonte'])
        for ts, sid, valor, status, fonte in linhas_brutas(ids, t0, t1):
            nome, un = _nome_unidade(sid)
            w.writerow([iso_ts(ts), f'{ts:.3f}', sid, nome, un, valor, status, fonte])
    return buf.getvalue()


def gerar_csv_eventos(ids, t0, t1):
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(['timestamp_iso', 'ts_epoch', 'sensor_id', 'sensor', 'tipo', 'detalhe'])
    for ts, sid, tipo, detalhe in reversed(consultar_eventos(ids, t0, t1)):
        w.writerow([iso_ts(ts), f'{ts:.3f}', sid or '', _nome_unidade(sid)[0] if sid else '', tipo, detalhe])
    return buf.getvalue()


def exportar(formato, ids, t0, t1, bucket):
    """Retorna (bytes, nome_do_arquivo, mimetype)."""
    base = 'sensores_' + datetime.now().strftime('%Y%m%d_%H%M%S')
    resumo = consultar_resumo(ids, t0, t1)
    meta = montar_metadados(ids, t0, t1, bucket, resumo)
    cfgs = consultar_configuracoes(t0, t1)
    if formato == 'csv':
        return gerar_csv_leituras(ids, t0, t1, bucket).encode('utf-8-sig'), base + '.csv', 'text/csv'
    if formato == 'json':
        if bucket:
            series = consultar_series(ids, t0, t1, bucket)
            leituras = [{'timestamp': iso_ts(p[0]), 'sensor_id': sid, 'media': p[1], 'minimo': p[2],
                         'maximo': p[3], 'amostras': p[4]} for sid, pts in series.items() for p in pts]
        else:
            leituras = [{'timestamp': iso_ts(ts), 'sensor_id': sid, 'valor': v, 'status': st, 'fonte': fo}
                        for ts, sid, v, st, fo in linhas_brutas(ids, t0, t1)]
        eventos = [{'timestamp': iso_ts(ts), 'sensor_id': sid, 'tipo': tipo, 'detalhe': det}
                   for ts, sid, tipo, det in reversed(consultar_eventos(ids, t0, t1))]
        pacote = {'metadados': meta, 'configuracao_atual': copy.deepcopy(CONFIG),
                  'historico_de_configuracoes': cfgs, 'eventos': eventos, 'leituras': leituras}
        return json.dumps(pacote, ensure_ascii=False, indent=1).encode('utf-8'), base + '.json', 'application/json'
    # zip
    leiame = (
        'Pacote exportado pelo Dashboard de sensores.\n\n'
        'leituras.csv        dados medidos (ver metadados.json para a descrição das colunas)\n'
        'eventos.csv         log: mudanças de status, alterações de configuração, início do sistema\n'
        'configuracoes.json  configurações em vigor no período (a vigente no início + as alteradas depois)\n'
        'metadados.json      período, resolução, sensores, faixas de operação, fontes dos dados\n'
    )
    mem = io.BytesIO()
    with zipfile.ZipFile(mem, 'w', zipfile.ZIP_DEFLATED) as z:
        z.writestr('LEIAME.txt', leiame)
        z.writestr('leituras.csv', gerar_csv_leituras(ids, t0, t1, bucket).encode('utf-8-sig'))
        z.writestr('eventos.csv', gerar_csv_eventos(ids, t0, t1).encode('utf-8-sig'))
        z.writestr('configuracoes.json', json.dumps(cfgs, ensure_ascii=False, indent=1))
        z.writestr('metadados.json', json.dumps(meta, ensure_ascii=False, indent=1))
    return mem.getvalue(), base + '.zip', 'application/zip'


def montar_relatorio(ids, t0, t1, resolucao):
    """Reúne tudo o que a tela de relatório mostra."""
    bucket = RESOLUCOES.get(resolucao)
    n_est = (t1 - t0) / max(CONFIG['gravacao_s'], 0.001)
    if bucket is None or (bucket == 0 and n_est > 5000):     # evita gráficos com dezenas de milhares de pontos
        bucket = bucket_auto(t0, t1)
    series = consultar_series(ids, t0, t1, bucket)
    resumo = consultar_resumo(ids, t0, t1)
    eventos = consultar_eventos(ids, t0, t1, limite=300)
    meta = montar_metadados(ids, t0, t1, bucket, resumo)
    return {'bucket': bucket, 'series': series, 'resumo': resumo, 'eventos': eventos, 'meta': meta}


# ============================================================
# 6. ANÁLISE — séries dos gráficos de detalhe
# ============================================================
def suavizar(vals, alpha=0.3):
    if not vals:
        return []
    out, acc = [], vals[0]
    for v in vals:
        acc = alpha * v + (1 - alpha) * acc
        out.append(acc)
    return out


def gerar_dados_stream(sid, num_pontos=NUM_PONTOS):
    s = snapshot(sid, com_historico=True)
    hist = s['hist']
    passo = max(0.05, CONFIG['intervalo_ms'] / 1000.0)
    if len(hist) < num_pontos:
        base = hist[0]['v'] if hist else s['valor']
        t0 = hist[0]['t'] if hist else datetime.now()
        falta = num_pontos - len(hist)
        pad = [{'t': t0 - timedelta(seconds=(falta - i) * passo), 'v': base} for i in range(falta)]
        hist = pad + hist
    hist = hist[-num_pontos:]
    centro = (s['op_min'] + s['op_max']) / 2
    meia = (s['op_max'] - s['op_min']) / 2
    tempos = [p['t'] for p in hist]
    medido = [p['v'] for p in hist]
    esperado = [centro] * len(medido)
    previsto = suavizar(medido)
    erro = [m - centro for m in medido]
    esforco = [abs(e) / meia * 100 for e in erro]           # 100 % = no limite da faixa
    return tempos, esperado, previsto, medido, erro, esforco


# ============================================================
# 7. TEMA, CSS E JAVASCRIPT (esferas e editor, desenhados no navegador)
# ============================================================
CSS = r'''
:root, :root[data-bs-theme="dark"] {
  --fundo:#1a1d20; --superficie:#23272b; --borda:#343a40;
  --texto:#f1f3f5; --texto-suave:#9aa0a6;
  --esfera:#2c3034; --esfera-atencao:#2c2a24; --esfera-problema:#3d1a1a; --borda-esfera:#444;
  --trilha:#3a3f44; --icone-bg:#3a3f44; --icone-borda:#555; --icone-traco:#777; --ponteiro:#ffffff;
  --laser-a:#2a2e33; --laser-b:#202327; --laser-sombra:rgba(0,0,0,.55); --laser-luz:rgba(255,255,255,.06);
  --laser-linha:rgba(255,255,255,.06); --laser-texto:#3d4349;
}
:root[data-bs-theme="light"] {
  --fundo:#f1f3f5; --superficie:#ffffff; --borda:#dee2e6;
  --texto:#212529; --texto-suave:#6c757d;
  --esfera:#e9ecef; --esfera-atencao:#f7f0d4; --esfera-problema:#f6d5d5; --borda-esfera:#adb5bd;
  --trilha:#ced4da; --icone-bg:#dee2e6; --icone-borda:#adb5bd; --icone-traco:#868e96; --ponteiro:#212529;
  --laser-a:#e7eaed; --laser-b:#dde1e5; --laser-sombra:rgba(0,0,0,.18); --laser-luz:rgba(255,255,255,.85);
  --laser-linha:rgba(0,0,0,.06); --laser-texto:#c3c9cf;
}
html, body { background: var(--fundo); color: var(--texto); }
.topbar { position:absolute; top:24px; left:28px; right:28px; display:flex; align-items:center;
          justify-content:space-between; z-index:20; }
.topbar .botoes { display:flex; gap:10px; }
.btn-icone { width:46px; height:46px; border-radius:50%; border:1px solid var(--borda);
             background:var(--superficie); color:var(--texto-suave); cursor:pointer; font-size:18px; flex:none; }
.btn-icone:hover { color:var(--texto); }
.legenda-esfera { margin-top:6px; font-size:16px; font-weight:600; color:var(--texto-suave); text-align:center; }
.gauge-host svg { display:block; }
/* editor interativo (tela de configurações) */
.gauge-editor { width:min(100%, 380px); margin:0 auto; }
.gauge-editor .ed-canvas { width:100%; aspect-ratio:1 / 1; }
.ed-barra { display:flex; align-items:center; justify-content:center; gap:10px; min-height:30px;
            font-weight:600; font-size:14px; flex-wrap:wrap; text-align:center; }
.ed-btn { border:1px solid var(--borda); background:var(--superficie); color:var(--texto-suave);
          border-radius:14px; padding:2px 12px; font-size:12px; cursor:pointer; }
.ed-dica { font-size:12px; color:var(--texto-suave); text-align:center; margin-top:2px; line-height:1.35; }
/* placeholder da logo: "gravação a laser" em tons de cinza do fundo */
.logo-laser { width:96px; height:96px; border-radius:50%; position:relative; flex:none;
  background: radial-gradient(circle at 32% 28%, var(--laser-a) 0%, var(--laser-b) 75%);
  box-shadow: inset 0 3px 8px var(--laser-sombra), inset 0 -2px 4px var(--laser-luz), 0 1px 0 var(--laser-luz); }
.logo-laser::before { content:''; position:absolute; inset:9px; border-radius:50%; opacity:.9;
  background: repeating-linear-gradient(135deg, var(--laser-linha) 0 1px, transparent 1px 4px);
  box-shadow: inset 0 0 0 1px var(--laser-linha); }
.logo-laser::after { content:'LOGO'; position:absolute; inset:0; display:flex; align-items:center;
  justify-content:center; font:700 12px/1 Arial,sans-serif; letter-spacing:3px; color:var(--laser-texto);
  text-shadow: 0 1px 0 var(--laser-luz), 0 -1px 0 var(--laser-sombra); }
.logo-img { width:96px; height:96px; border-radius:50%; object-fit:contain; }
.meta-pre { background:var(--superficie); border:1px solid var(--borda); border-radius:8px; padding:12px;
            font-size:12px; max-height:360px; overflow:auto; color:var(--texto); }
'''

JS_GAUGE = r'''
(function () {
  var NS = 'http://www.w3.org/2000/svg', XL = 'http://www.w3.org/1999/xlink';
  var CX = 120, CY = 120, R_ARCO = 100, STROKE_W = 16, R_ESFERA = 80;
  var CIRC = 2 * Math.PI * R_ARCO, ARCO_TOTAL = CIRC * 0.75, R_OUTER = R_ARCO + STROKE_W / 2;
  var BRILHO = 'rgba(255,255,255,0.4)';
  var estado = { sensores: {}, intervalo_ms: 250 };
  var gauges = new Map();
  var editores = new Map();
  var uid = 0;

  var GRAD = {
    temp: ['#4dabf7', '#00d2ff', '#ff6b6b'],
    turb: ['#fcc419', '#f59f00', '#d9480f'],
    cond: ['#fcc419', '#f59f00', '#e67700'],
    generico: ['#b197fc', '#845ef7', '#7048e8']
  };
  function corAtual(tipo, p) {
    if (tipo === 'temp') return p < 0.3 ? '#4dabf7' : (p > 0.7 ? '#ff6b6b' : '#00d2ff');
    if (tipo === 'turb') return p < 0.3 ? '#fcc419' : (p > 0.7 ? '#d9480f' : '#f59f00');
    if (tipo === 'cond') return p < 0.3 ? '#fcc419' : (p > 0.7 ? '#e67700' : '#f59f00');
    return p < 0.3 ? '#b197fc' : (p > 0.7 ? '#7048e8' : '#845ef7');
  }
  function escurecer(hex, f) {
    var n = parseInt(hex.slice(1), 16), r = (n >> 16) & 255, g = (n >> 8) & 255, b = n & 255;
    return 'rgb(' + Math.round(r * (1 - f)) + ',' + Math.round(g * (1 - f)) + ',' + Math.round(b * (1 - f)) + ')';
  }
  function clamp(x, a, b) { return Math.max(a, Math.min(b, x)); }
  function el(tag, attrs, parent) {
    var e = document.createElementNS(NS, tag);
    for (var k in attrs) { e.setAttribute(k, attrs[k]); }
    if (parent) { parent.appendChild(e); }
    return e;
  }
  function css(e, props) { for (var k in props) { e.style.setProperty(k, props[k]); } return e; }
  function posicao(p, r) {
    var a = (-135 + p * 270 - 90) * Math.PI / 180;
    return [CX + r * Math.cos(a), CY + r * Math.sin(a)];
  }
  // mesma regra do Python (avaliar): [status, período do piscar em segundos]
  function avaliarJS(v, lo, hi, margemPct) {
    if (v < lo || v > hi) { return ['problema', 0.6]; }
    var m = (hi - lo) * margemPct / 100, dist = Math.min(v - lo, hi - v);
    if (m > 0 && dist < m) { return ['atencao', 1.6 + (0.25 - 1.6) * (1 - dist / m)]; }
    return ['normal', 1];
  }

  // ---------- ícones (idênticos aos originais; 'fills' recebem a cor atual) ----------
  function desenharIcone(tipo, bg, fg, fills) {
    var BGF = { 'fill': 'var(--icone-bg)', 'stroke': 'var(--icone-borda)' };
    if (tipo === 'temp') {
      css(el('rect', { x: 42, y: 15, width: 16, height: 55, rx: 8, 'stroke-width': 2 }, bg), BGF);
      css(el('circle', { cx: 50, cy: 75, r: 19, 'stroke-width': 2 }, bg), BGF);
      [[30, 25, 40, 25], [32, 40, 40, 40], [30, 55, 40, 55]].forEach(function (l) {
        css(el('line', { x1: l[0], y1: l[1], x2: l[2], y2: l[3], 'stroke-width': 2 }, bg), { stroke: 'var(--icone-traco)' });
      });
      el('rect', { x: 45, y: 20, width: 4, height: 40, rx: 2, fill: BRILHO }, bg);
      fills.push(el('rect', { x: 44, y: 18, width: 12, height: 52, rx: 6 }, fg));
      fills.push(el('circle', { cx: 50, cy: 75, r: 16 }, fg));
      el('circle', { cx: 45, cy: 70, r: 4, fill: BRILHO }, fg);
    } else if (tipo === 'turb') {
      css(el('path', { d: 'M 50 15 C 50 15, 78 42, 78 65 C 78 82, 65 92, 50 92 C 35 92, 22 82, 22 65 C 22 42, 50 15, 50 15 Z', 'stroke-width': 2 }, bg), BGF);
      el('path', { d: 'M 32 60 C 32 45, 42 30, 48 25', fill: 'none', stroke: BRILHO, 'stroke-width': 4, 'stroke-linecap': 'round' }, bg);
      fills.push(el('path', { d: 'M 50 17 C 50 17, 76 44, 76 65 C 76 81, 63.5 90, 50 90 C 36.5 90, 24 81, 24 65 C 24 44, 50 17, 50 17 Z' }, fg));
      el('path', { d: 'M 24 65 Q 34 58, 50 65 T 76 65', fill: 'none', stroke: BRILHO, 'stroke-width': 2 }, fg);
    } else if (tipo === 'cond') {
      var pth = 'M 55 10 L 25 55 L 45 55 L 40 90 L 75 45 L 55 45 L 60 10 Z';
      css(el('path', { d: pth, 'stroke-width': 3, 'stroke-linejoin': 'round' }, bg), BGF);
      el('line', { x1: 15, y1: 45, x2: 22, y2: 40, stroke: BRILHO, 'stroke-width': 2, 'stroke-linecap': 'round' }, bg);
      el('line', { x1: 80, y1: 55, x2: 87, y2: 60, stroke: BRILHO, 'stroke-width': 2, 'stroke-linecap': 'round' }, bg);
      fills.push(el('path', { d: pth, 'stroke-linejoin': 'round' }, fg));
      el('line', { x1: 50, y1: 25, x2: 40, y2: 55, stroke: BRILHO, 'stroke-width': 2, 'stroke-linecap': 'round' }, fg);
    } else {   // genérico: chip
      [34, 50, 66].forEach(function (x) {
        css(el('line', { x1: x, y1: 12, x2: x, y2: 24, 'stroke-width': 3, 'stroke-linecap': 'round' }, bg), { stroke: 'var(--icone-traco)' });
        css(el('line', { x1: x, y1: 76, x2: x, y2: 88, 'stroke-width': 3, 'stroke-linecap': 'round' }, bg), { stroke: 'var(--icone-traco)' });
      });
      css(el('rect', { x: 22, y: 22, width: 56, height: 56, rx: 8, 'stroke-width': 2 }, bg), BGF);
      fills.push(el('rect', { x: 26, y: 26, width: 48, height: 48, rx: 6 }, fg));
      el('rect', { x: 40, y: 40, width: 20, height: 20, rx: 3, fill: BRILHO }, fg);
    }
  }

  // ---------- construção do SVG (uma vez por esfera) ----------
  function criar(host, sid, e) {
    while (host.firstChild) { host.removeChild(host.firstChild); }
    var id = 'g' + (++uid), tipo = e.tipo;
    var svg = el('svg', { viewBox: '0 0 240 240' }, null);
    svg.style.cssText = 'width:100%;height:100%;display:block;pointer-events:none;';
    var defs = el('defs', {}, svg);
    var cores = GRAD[tipo] || GRAD.generico;

    var grad = el('linearGradient', {
      id: 'grad_' + id, gradientUnits: 'userSpaceOnUse',
      x1: CX - R_ARCO * 0.7071, y1: CY, x2: CX + R_ARCO * 0.7071, y2: CY,
      gradientTransform: 'rotate(-135 ' + CX + ' ' + CY + ')'
    }, defs);
    [0, 50, 100].forEach(function (o, i) { el('stop', { offset: o + '%', 'stop-color': cores[i] }, grad); });

    var clip = el('clipPath', { id: 'cp_' + id }, defs);
    var clipRect = el('rect', { x: -20, y: 0, width: 140, height: 100 }, clip);

    var rTxt = 98, cyTxt = CY + 15, rad = Math.PI / 180;
    var xi = CX + rTxt * Math.cos(150 * rad), yi = cyTxt + rTxt * Math.sin(150 * rad);
    var xf = CX + rTxt * Math.cos(30 * rad), yf = cyTxt + rTxt * Math.sin(30 * rad);
    el('path', { id: 'pt_' + id, fill: 'none',
      d: 'M ' + xi.toFixed(1) + ' ' + yi.toFixed(1) + ' A ' + rTxt + ' ' + rTxt + ' 0 0 0 ' + xf.toFixed(1) + ' ' + yf.toFixed(1) }, defs);

    var rot = 'rotate(135 ' + CX + ' ' + CY + ')';
    var dashTotal = ARCO_TOTAL + ' ' + CIRC;
    var arco = { cx: CX, cy: CY, r: R_ARCO, fill: 'none', 'stroke-width': STROKE_W, 'stroke-linecap': 'round', transform: rot };
    function circ(extra) { var a = {}; for (var k in arco) { a[k] = arco[k]; } for (var j in extra) { a[j] = extra[j]; } return a; }

    // brilho neon sem filtro de desfoque (barato): dois traços largos e translúcidos
    var halo = el('circle', circ({ 'stroke-dasharray': dashTotal, 'stroke-width': 30, opacity: 0.14 }), svg);
    var halo2 = el('circle', circ({ 'stroke-dasharray': dashTotal, 'stroke-width': 23, opacity: 0.22 }), svg);
    css(el('circle', circ({ 'stroke-dasharray': dashTotal }), svg), { stroke: 'var(--trilha)' });
    el('circle', circ({ 'stroke-dasharray': dashTotal, stroke: 'url(#grad_' + id + ')', opacity: 0.22 }), svg);
    var ativo = el('circle', circ({ stroke: 'url(#grad_' + id + ')', opacity: 1 }), svg);

    var tickMin = css(el('line', { 'stroke-width': 2.5, 'stroke-linecap': 'round', opacity: 0.85 }, svg), { stroke: 'var(--ponteiro)' });
    var tickMax = css(el('line', { 'stroke-width': 2.5, 'stroke-linecap': 'round', opacity: 0.85 }, svg), { stroke: 'var(--ponteiro)' });

    var esfera = css(el('circle', { cx: CX, cy: CY, r: R_ESFERA, 'stroke-width': 2 }, svg),
                     { fill: 'var(--esfera)', stroke: 'var(--borda-esfera)' });

    var gi = el('g', { transform: 'translate(' + CX + ',' + CY + ') scale(1.4) translate(-50,-50)' }, svg);
    var bg = el('g', {}, gi);
    var fg = el('g', { 'clip-path': 'url(#cp_' + id + ')' }, gi);
    var fills = [];
    desenharIcone(tipo, bg, fg, fills);

    var fillVermelho = el('circle', { cx: CX, cy: CY, r: R_ESFERA, fill: '#e74c3c', opacity: 0 }, svg);
    var anel = el('circle', { cx: CX, cy: CY, r: R_ESFERA, fill: 'none', stroke: '#2ecc71', 'stroke-width': 4 }, svg);

    var texto = el('text', { 'font-family': 'Arial, sans-serif', 'font-weight': 900, 'text-anchor': 'middle' }, svg);
    texto.style.letterSpacing = '0.5px';
    texto.style.paintOrder = 'stroke'; texto.style.strokeWidth = '3px'; texto.style.strokeLinejoin = 'round';
    var tp = el('textPath', { href: '#pt_' + id, startOffset: '50%' }, texto);
    tp.setAttributeNS(XL, 'xlink:href', '#pt_' + id);

    var ponteiro = el('g', {}, svg);
    css(el('polygon', { points: (R_OUTER - 10) + ',0 ' + (R_OUTER + 2) + ',-7 ' + (R_OUTER + 2) + ',7',
                        'stroke-width': 2, 'paint-order': 'stroke' }, ponteiro), { fill: 'var(--ponteiro)', stroke: 'rgba(0,0,0,0.45)' });

    host.appendChild(svg);
    return {
      host: host, svg: svg, sid: sid, tipo: tipo,
      pct: e.pct, valor: e.valor, periodo: e.periodo, fase: 0, statusAnt: null,
      halo: halo, halo2: halo2, ativo: ativo, tickMin: tickMin, tickMax: tickMax, esfera: esfera,
      fills: fills, clipRect: clipRect, fillVermelho: fillVermelho, anel: anel,
      texto: texto, tp: tp, ponteiro: ponteiro,
      txtAnt: '', ticksAnt: ''
    };
  }

  // ---------- atualização por quadro ----------
  // grava o atributo só quando o valor mudou (evita repintar à toa; poupa o tablet)
  function sa(node, nome, valor) {
    var v = String(valor), k = '_' + nome;
    if (node[k] !== v) { node[k] = v; node.setAttribute(nome, v); }
  }
  function atualizar(g, e, dt) {
    var k = 1 - Math.exp(-dt / 0.15);
    g.pct += (e.pct - g.pct) * k;
    g.valor += (e.valor - g.valor) * k;
    g.periodo += (e.periodo - g.periodo) * k;
    var p = clamp(g.pct, 0, 1);
    g.fase = (g.fase + dt / Math.max(0.1, g.periodo)) % 1;
    var onda = 0.5 + 0.5 * Math.cos(2 * Math.PI * g.fase);       // 1 -> 0 -> 1

    var claro = document.documentElement.getAttribute('data-bs-theme') === 'light';
    var cor = corAtual(g.tipo, p);
    var corTxt = claro ? escurecer(cor, 0.35) : cor;

    sa(g.halo, 'stroke', cor); sa(g.halo2, 'stroke', cor);
    sa(g.ativo, 'stroke-dasharray', Math.max(ARCO_TOTAL * p, 0.1).toFixed(2) + ' ' + CIRC.toFixed(2));
    g.fills.forEach(function (f) { sa(f, 'fill', cor); });
    var yf = 100 - p * 100;
    sa(g.clipRect, 'y', yf.toFixed(1)); sa(g.clipRect, 'height', (100 - yf).toFixed(1));
    sa(g.ponteiro, 'transform', 'translate(' + CX + ',' + CY + ') rotate(' + (-135 + p * 270 - 90).toFixed(1) + ')');

    var t = g.valor.toFixed(1) + (e.unidade ? ' ' + e.unidade : '');
    if (t !== g.txtAnt) {
      g.tp.textContent = t; g.txtAnt = t;
      sa(g.texto, 'font-size', t.length <= 6 ? 30 : (t.length <= 8 ? 24 : 20));
    }
    sa(g.texto, 'fill', corTxt);
    var contorno = claro ? 'rgba(255,255,255,0.75)' : 'rgba(0,0,0,0.55)';
    if (g.contorno !== contorno) { g.contorno = contorno; g.texto.style.stroke = contorno; }

    var chave = e.pct_op_min + '|' + e.pct_op_max;
    if (chave !== g.ticksAnt) {
      g.ticksAnt = chave;
      [[g.tickMin, e.pct_op_min], [g.tickMax, e.pct_op_max]].forEach(function (par) {
        var a = posicao(par[1], R_ARCO - 13), b = posicao(par[1], R_ARCO + 13);
        sa(par[0], 'x1', a[0].toFixed(2)); sa(par[0], 'y1', a[1].toFixed(2));
        sa(par[0], 'x2', b[0].toFixed(2)); sa(par[0], 'y2', b[1].toFixed(2));
      });
    }

    // status: verde estático | amarelo piscando | vermelho piscando
    if (e.status !== g.statusAnt) {
      g.statusAnt = e.status;
      var fundo = e.status === 'problema' ? 'var(--esfera-problema)' : (e.status === 'atencao' ? 'var(--esfera-atencao)' : 'var(--esfera)');
      g.esfera.style.setProperty('fill', fundo);
      if (e.status === 'normal') {
        sa(g.anel, 'stroke', '#2ecc71'); sa(g.anel, 'stroke-width', 4);
        sa(g.anel, 'opacity', 1); sa(g.fillVermelho, 'opacity', 0);
      } else if (e.status === 'atencao') {
        sa(g.anel, 'stroke', '#f1c40f'); sa(g.anel, 'stroke-width', 5);
        sa(g.fillVermelho, 'opacity', 0);
      } else {
        sa(g.anel, 'opacity', 0);
      }
    }
    if (e.status === 'atencao') {
      sa(g.anel, 'opacity', (0.15 + 0.85 * onda).toFixed(2));
    } else if (e.status === 'problema') {
      sa(g.fillVermelho, 'opacity', (0.35 + 0.55 * onda).toFixed(2));
    }
  }

  // =====================================================================
  //  EDITOR INTERATIVO (tela de configurações)
  //  A esfera vira o controle: limites, margem e escala arrastáveis; os campos
  //  digitáveis do Dash continuam sendo o padrão e ficam sincronizados.
  // =====================================================================
  var SEL = { tipo: '.cfg-tipo', unidade: '.cfg-un', emin: '.cfg-emin', emax: '.cfg-emax',
              opmin: '.cfg-opmin', opmax: '.cfg-opmax', margem: '.cfg-margem' };
  var COR_STATUS = { normal: '#2ecc71', atencao: '#f1c40f', problema: '#e74c3c' };
  var ROT_STATUS = { normal: 'Normal', atencao: 'Atenção', problema: 'Problema' };
  var R_BANDA = 116, R_MARGEM = 100;

  function passoDe(span) { return Math.pow(10, Math.floor(Math.log10(Math.max(span, 1e-9) / 200))); }
  function arredondar(x, passo) {
    var dec = Math.max(0, -Math.floor(Math.log10(passo) + 1e-9));
    return Number((Math.round(x / passo) * passo).toFixed(dec));
  }
  function fmt(x) { return String(Math.round(x * 100) / 100); }
  function arcoPath(p1, p2, r) {
    if (p2 - p1 < 0.0008) { return ''; }
    var a = posicao(p1, r), b = posicao(p2, r), grande = ((p2 - p1) * 270 > 180) ? 1 : 0;
    return 'M ' + a[0].toFixed(2) + ' ' + a[1].toFixed(2) + ' A ' + r + ' ' + r + ' 0 ' + grande + ' 1 ' +
           b[0].toFixed(2) + ' ' + b[1].toFixed(2);
  }
  function mover(g, xy) { g.setAttribute('transform', 'translate(' + xy[0].toFixed(2) + ',' + xy[1].toFixed(2) + ')'); }

  function sincronizar(ed) {          // lê os campos digitáveis (Dash) -> estado do editor
    var l = ed.linha, v = ed.v;
    var t = l.querySelector(SEL.tipo); if (t && t.value) { v.tipo = t.value; }
    var u = l.querySelector(SEL.unidade); if (u) { v.unidade = u.value; }
    ['emin', 'emax', 'opmin', 'opmax', 'margem'].forEach(function (k) {
      var i = l.querySelector(SEL[k]);
      if (i) { var x = parseFloat(i.value); if (isFinite(x)) { v[k] = x; } }
    });
  }

  function escrever(ed, fam, val) {   // editor -> campo digitável (Dash)
    try {
      if (window.dash_clientside && window.dash_clientside.set_props) {
        window.dash_clientside.set_props({ type: 'cfg-' + fam, id: ed.sid }, { value: val });
        return;
      }
    } catch (x) { }
    var inp = ed.linha.querySelector(SEL[fam]);      // alternativa para versões antigas do Dash
    if (!inp) { return; }
    var setter = Object.getOwnPropertyDescriptor(window.HTMLInputElement.prototype, 'value').set;
    setter.call(inp, String(val));
    inp.dispatchEvent(new Event('input', { bubbles: true }));
  }

  function ponto(ed, ev) {
    var m = ed.g.svg.getScreenCTM(); if (!m) { return null; }
    var pt = ed.g.svg.createSVGPoint(); pt.x = ev.clientX; pt.y = ev.clientY;
    return pt.matrixTransform(m.inverse());
  }
  function pctDoPonto(pt) {           // posição do ponteiro do mouse/dedo -> fração 0..1 da escala
    var a = Math.atan2(pt.y - CY, pt.x - CX) * 180 / Math.PI;
    if (a > 45 && a < 135) { a = (a < 90) ? 45 : -225; }
    else if (a >= 135) { a -= 360; }
    return clamp((a + 225) / 270, 0, 1);
  }

  function arrastar(ed, a, ev) {
    var v = ed.v, t = a.tipo, span = v.emax - v.emin, passo = passoDe(span), x;
    if (t === 'emin' || t === 'emax') {                 // extremos da escala: arraste na horizontal
      var refSpan = a.ref.emax - a.ref.emin, dx = (ev.clientX - a.x0) * a.k;
      x = arredondar(a.ref[t] + dx * refSpan / 100, passoDe(refSpan));
      if (t === 'emin') { x = Math.min(x, v.opmin); } else { x = Math.max(x, v.opmax); }
      v[t] = x; ed.pend[t] = x;
      return;
    }
    var pt = ponto(ed, ev); if (!pt) { return; }
    x = v.emin + pctDoPonto(pt) * span;
    var gap = Math.max(passo, span * 0.01);
    if (t === 'lo') { x = clamp(arredondar(x, passo), v.emin, v.opmax - gap); v.opmin = x; ed.pend.opmin = x; }
    else if (t === 'hi') { x = clamp(arredondar(x, passo), v.opmin + gap, v.emax); v.opmax = x; ed.pend.opmax = x; }
    else if (t === 'mlo' || t === 'mhi') {
      var larg = v.opmax - v.opmin; if (larg <= 0) { return; }
      var d = (t === 'mlo') ? (x - v.opmin) : (v.opmax - x);
      var m = clamp(Math.round(d / larg * 1000) / 10, 1, 50);
      v.margem = m; ed.pend.margem = m;
    } else if (t === 'sim') {
      ed.sim = true; ed.simValor = x; ed.btn.style.display = '';
    }
  }

  function ligar(ed, g, tipo) {
    g.addEventListener('pointerdown', function (ev) {
      ev.preventDefault(); ev.stopPropagation();
      try { g.setPointerCapture(ev.pointerId); } catch (x) { }
      var r = ed.g.svg.getBoundingClientRect();
      ed.arrasto = { tipo: tipo, id: ev.pointerId, x0: ev.clientX, y0: ev.clientY, moveu: false,
                     ref: { emin: ed.v.emin, emax: ed.v.emax }, k: 288 / Math.max(1, r.width) };
    });
    g.addEventListener('pointermove', function (ev) {
      var a = ed.arrasto; if (!a || a.id !== ev.pointerId) { return; }
      if (!a.moveu && Math.abs(ev.clientX - a.x0) + Math.abs(ev.clientY - a.y0) > 3) { a.moveu = true; }
      if (a.moveu) { arrastar(ed, a, ev); }
    });
    function fim(ev) {
      var a = ed.arrasto; if (!a || a.id !== ev.pointerId) { return; }
      ed.arrasto = null;
      if (!a.moveu && (a.tipo === 'emin' || a.tipo === 'emax')) {      // toque simples: edita digitando
        var i = ed.linha.querySelector(SEL[a.tipo]);
        if (i) { i.focus(); try { i.select(); } catch (x) { } }
      }
    }
    g.addEventListener('pointerup', fim);
    g.addEventListener('pointercancel', fim);
  }

  function alca(ed, ov, tipo, r, fill, stroke, cursor) {
    var g = el('g', {}, ov);
    g.style.cssText = 'pointer-events:all;touch-action:none;cursor:' + cursor + ';';
    el('circle', { r: 17, fill: 'rgba(0,0,0,0.001)' }, g);              // área de toque maior
    css(el('circle', { r: r, 'stroke-width': 3 }, g), { fill: fill, stroke: stroke });
    ligar(ed, g, tipo);
    return g;
  }
  function pilula(ed, ov, tipo) {
    var g = el('g', {}, ov);
    g.style.cssText = 'pointer-events:all;touch-action:none;cursor:ew-resize;';
    css(el('rect', { x: -25, y: -11, width: 50, height: 22, rx: 11, 'stroke-width': 1.5 }, g),
        { fill: 'var(--superficie)', stroke: 'var(--borda-esfera)' });
    var t = el('text', { 'text-anchor': 'middle', y: 4.5, 'font-size': 12, 'font-weight': 700 }, g);
    css(t, { fill: 'var(--texto)', 'pointer-events': 'none' });
    ligar(ed, g, tipo);
    return { g: g, t: t };
  }
  function rotulo(ov) {
    var t = el('text', { 'text-anchor': 'middle', 'font-size': 12, 'font-weight': 700 }, ov);
    return css(t, { fill: 'var(--texto)', 'pointer-events': 'none' });
  }

  function montarEditorSvg(ed, e) {
    ed.g = criar(ed.canvas, ed.sid, e);
    var svg = ed.g.svg;
    svg.setAttribute('viewBox', '-24 -24 288 288');
    var ov = el('g', {}, svg);
    var cores = ['#e74c3c', '#f1c40f', '#2ecc71', '#f1c40f', '#e74c3c'];
    ed.bandas = cores.map(function (c) { return el('path', { fill: 'none', 'stroke-width': 6, stroke: c, opacity: 0.9, d: '' }, ov); });
    ed.chaveBandas = '';
    ed.rotLo = rotulo(ov); ed.rotHi = rotulo(ov);
    ed.mLo = alca(ed, ov, 'mlo', 6, '#f1c40f', 'var(--fundo)', 'grab');
    ed.mHi = alca(ed, ov, 'mhi', 6, '#f1c40f', 'var(--fundo)', 'grab');
    ed.hLo = alca(ed, ov, 'lo', 9, 'var(--superficie)', 'var(--ponteiro)', 'grab');
    ed.hHi = alca(ed, ov, 'hi', 9, 'var(--superficie)', 'var(--ponteiro)', 'grab');
    ed.pMin = pilula(ed, ov, 'emin'); ed.pMax = pilula(ed, ov, 'emax');
    ed.hSim = alca(ed, ov, 'sim', 8, 'rgba(255,255,255,0.18)', 'var(--ponteiro)', 'grab');
    ed.txtAnt = {};
  }

  function setTxt(ed, chave, node, txt) {
    if (ed.txtAnt[chave] !== txt) { node.textContent = txt; ed.txtAnt[chave] = txt; }
  }

  function overlay(ed, P) {
    var v = ed.v, pLo = P(v.opmin), pHi = P(v.opmax), valida = pHi > pLo;
    var m = valida ? (pHi - pLo) * clamp(v.margem, 0, 50) / 100 : 0;
    var cortes = [0, pLo, pLo + m, pHi - m, pHi, 1];
    var chave = cortes.join(',') + valida;
    if (chave !== ed.chaveBandas) {
      ed.chaveBandas = chave;
      for (var i = 0; i < 5; i++) { ed.bandas[i].setAttribute('d', valida ? arcoPath(cortes[i], cortes[i + 1], R_BANDA) : ''); }
    }
    mover(ed.hLo, posicao(pLo, R_BANDA)); mover(ed.hHi, posicao(pHi, R_BANDA));
    mover(ed.mLo, posicao(pLo + m, R_MARGEM)); mover(ed.mHi, posicao(pHi - m, R_MARGEM));
    var a = posicao(pLo, 134), b = posicao(pHi, 134);
    ed.rotLo.setAttribute('x', a[0]); ed.rotLo.setAttribute('y', a[1] + 4);
    ed.rotHi.setAttribute('x', b[0]); ed.rotHi.setAttribute('y', b[1] + 4);
    setTxt(ed, 'lo', ed.rotLo, fmt(v.opmin)); setTxt(ed, 'hi', ed.rotHi, fmt(v.opmax));
    mover(ed.pMin.g, posicao(0, 150)); mover(ed.pMax.g, posicao(1, 150));
    setTxt(ed, 'emin', ed.pMin.t, fmt(v.emin)); setTxt(ed, 'emax', ed.pMax.t, fmt(v.emax));
    mover(ed.hSim, posicao(clamp(ed.g.pct, 0, 1), 104));
  }

  function criarEditor(host) {
    var linha = host.closest('.cfg-linha');
    if (!linha) { return null; }
    while (host.firstChild) { host.removeChild(host.firstChild); }
    var canvas = document.createElement('div'); canvas.className = 'ed-canvas';
    var barra = document.createElement('div'); barra.className = 'ed-barra';
    var leg = document.createElement('span');
    var btn = document.createElement('button'); btn.type = 'button'; btn.className = 'ed-btn';
    btn.textContent = '↺ usar valor real'; btn.style.display = 'none';
    barra.appendChild(leg); barra.appendChild(btn);
    var dica = document.createElement('div'); dica.className = 'ed-dica';
    dica.textContent = 'Arraste: ○ limites da faixa · ● margem de alerta · extremos = escala · ○ no ponteiro = simular valor. ' +
                       'Toque num extremo da escala para digitar.';
    host.appendChild(canvas); host.appendChild(barra); host.appendChild(dica);
    var ed = { host: host, linha: linha, sid: host.getAttribute('data-sid'), canvas: canvas, leg: leg, btn: btn,
               v: { tipo: 'generico', unidade: '', emin: 0, emax: 100, opmin: 20, opmax: 80, margem: 20 },
               g: null, sim: false, simValor: 0, arrasto: null, pend: {}, legTxt: '', txtAnt: {} };
    btn.addEventListener('click', function () { ed.sim = false; btn.style.display = 'none'; });
    sincronizar(ed);
    return ed;
  }

  function quadroEditor(ed, dt) {
    var v = ed.v, span = v.emax - v.emin; if (!(span > 0)) { span = 1; }
    function P(x) { return clamp((x - v.emin) / span, 0, 1); }
    var real = estado.sensores[ed.sid];
    var valor = ed.sim ? ed.simValor : (real ? real.valor : (v.opmin + v.opmax) / 2);
    var av = avaliarJS(valor, v.opmin, v.opmax, v.margem);
    var e = { tipo: v.tipo, unidade: v.unidade, valor: valor, pct: P(valor),
              pct_op_min: P(v.opmin), pct_op_max: P(v.opmax), status: av[0], periodo: av[1] };
    if (!ed.g || ed.g.tipo !== v.tipo || ed.g.svg.parentNode !== ed.canvas) { montarEditorSvg(ed, e); }
    atualizar(ed.g, e, dt);
    overlay(ed, P);

    var invalido = !(v.emin < v.emax) || !(v.opmin < v.opmax) || v.opmin < v.emin || v.opmax > v.emax ||
                   !(v.margem > 0 && v.margem <= 50);
    var txt = (ed.sim ? 'Simulado: ' : 'Valor real: ') + fmt(valor) + (v.unidade ? ' ' + v.unidade : '') +
              ' — ' + ROT_STATUS[av[0]] + (invalido ? '  ⚠ faixa inválida' : '');
    if (txt !== ed.legTxt) { ed.legTxt = txt; ed.leg.textContent = txt; ed.leg.style.color = COR_STATUS[av[0]]; }

    for (var k in ed.pend) { escrever(ed, k, ed.pend[k]); }      // grava nos campos digitáveis
    ed.pend = {};
  }

  function aoDigitar(ev) {            // campo digitado -> editor
    var t = ev.target;
    if (!t || !t.closest) { return; }
    var linha = t.closest('.cfg-linha');
    if (!linha) { return; }
    editores.forEach(function (ed) { if (ed.linha === linha && !ed.arrasto) { sincronizar(ed); } });
  }
  document.addEventListener('input', aoDigitar, true);
  document.addEventListener('change', aoDigitar, true);

  // ---------- laço de animação ----------
  function naTela(n) {                  // só desenha o que está visível (não gasta bateria com o resto)
    if (n.offsetParent === null) { return false; }
    var r = n.getBoundingClientRect();
    return r.width > 0 && r.bottom > -60 && r.top < window.innerHeight + 60;
  }
  var ultimo = 0;
  function laco(ts) {
    requestAnimationFrame(laco);
    var dt = (ts - ultimo) / 1000;
    if (document.hidden) { ultimo = ts; return; }     // aba em segundo plano: pausa
    if (dt < 0.04) { return; }                        // ~24 fps
    ultimo = ts;
    dt = Math.min(dt, 0.25);

    var hosts = document.querySelectorAll('.gauge-host');
    for (var i = 0; i < hosts.length; i++) {
      var host = hosts[i], sid = host.getAttribute('data-sid');
      var e = estado.sensores[sid];
      if (!e || !naTela(host)) { continue; }
      var g = gauges.get(host);
      if (!g || g.sid !== sid || g.tipo !== e.tipo || g.svg.parentNode !== host) {
        g = criar(host, sid, e);
        gauges.set(host, g);
      }
      atualizar(g, e, dt);
      g.svg.style.opacity = e.velho ? 0.35 : 1;          // dado antigo (Arduino parado) fica esmaecido
    }
    gauges.forEach(function (g, h) { if (!h.isConnected) { gauges.delete(h); } });

    var eds = document.querySelectorAll('.gauge-editor');
    for (var j = 0; j < eds.length; j++) {
      var h = eds[j];
      if (!naTela(h)) { continue; }
      var ed = editores.get(h);
      if (!ed || ed.sid !== h.getAttribute('data-sid') || !h.contains(ed.canvas)) {
        ed = criarEditor(h);
        if (!ed) { continue; }
        editores.set(h, ed);
      }
      quadroEditor(ed, dt);
    }
    editores.forEach(function (ed, h) { if (!h.isConnected) { editores.delete(h); } });
  }

  // ---------- leitura dos valores (rota Flask) ----------
  function consultar() {
    fetch('/api/estado', { cache: 'no-store' })
      .then(function (r) { return r.json(); })
      .then(function (d) { estado = d; if (window.__aoEstado) { window.__aoEstado(d); } })
      .catch(function () { })
      .then(function () { setTimeout(consultar, document.hidden ? 1500 : Math.max(50, estado.intervalo_ms || 250)); });
  }

  window.SensorDash = {
    estado: function () { return estado; }, clamp: clamp, fmt: fmt, el: el, css: css, naTela: naTela,
    COR_STATUS: COR_STATUS, ROT_STATUS: ROT_STATUS
  };
  consultar();
  requestAnimationFrame(laco);
})();
'''

CSS_EXTRA = r'''
/* ---------- estrutura responsiva ---------- */
.raiz { padding: clamp(12px, 3vw, 40px); }
.tela-home { min-height:100vh; align-items:center; justify-content:center; padding:120px clamp(8px, 3vw, 40px) 40px; }
.home-grade { display:grid; grid-template-columns: repeat(auto-fit, minmax(min(240px, 100%), 1fr));
              gap:clamp(16px, 3vw, 48px); width:100%; justify-items:center; align-items:start; margin:0 auto; }
.home-tile { width:100%; cursor:pointer; }
.home-tile .gauge-host { width:100%; aspect-ratio:1 / 1; }
.home-tile .kpi-host, .home-tile .sema-host { width:100%; height:220px; }
.home-tile .barra-host, .home-tile .velo-host { width:100%; }
.vazio { color:var(--texto-suave); font-size:18px; text-align:center; padding:24px; }
.topbar { gap:10px; }
.badge-fonte { font-size:13px; font-weight:700; padding:4px 12px; border-radius:999px; border:1px solid var(--borda);
               background:var(--superficie); white-space:nowrap; margin:0 auto; }
.badge-fonte.ok { color:#2ecc71; border-color:#2ecc71; }
.badge-fonte.erro { color:#e74c3c; border-color:#e74c3c; }
.badge-fonte.sim { color:#f1c40f; border-color:#f1c40f; }

/* ---------- tela de detalhe ---------- */
.detalhe-topo { display:flex; align-items:center; gap:14px; flex-wrap:wrap; margin-bottom:18px; }
.detalhe-topo h2 { margin:0; font-weight:700; font-size:clamp(1.3rem, 3.5vw, 2rem); flex:1 1 200px; }
.grade { display:grid; grid-template-columns:repeat(12, minmax(0, 1fr)); gap:16px; align-items:stretch; }
.wg { position:relative; display:flex; flex-direction:column; min-width:0; grid-column:span 4; }
.wg[data-w="3"]  { grid-column:span 3; }
.wg[data-w="4"]  { grid-column:span 4; }
.wg[data-w="6"]  { grid-column:span 6; }
.wg[data-w="12"] { grid-column:span 12; }
.wg-corpo { position:relative; flex:1 1 auto; display:flex; flex-direction:column; min-height:200px; min-width:0; }
.wg-corpo > .gauge-host, .wg-corpo > .kpi-host, .wg-corpo > .barra-host,
.wg-corpo > .velo-host, .wg-corpo > .sema-host { flex:1 1 auto; }
.wg-titulo { font-size:13px; font-weight:600; letter-spacing:.04em; text-transform:uppercase;
             color:var(--texto-suave); padding:0 40px 4px 4px; }
.wg .gauge-host { width:100%; height:100%; }
.wg[data-tipo="esfera"] .wg-corpo { min-height:0; aspect-ratio:1 / 1; width:100%; max-width:420px; margin:0 auto; flex:0 0 auto; }
.wg[data-tipo="kpi"] .wg-corpo, .wg[data-tipo="semaforo"] .wg-corpo { min-height:240px; }
.wg[data-tipo="velocimetro"] .wg-corpo, .wg[data-tipo="barra"] .wg-corpo { min-height:170px; justify-content:center; }
.wg[data-tipo="metricas"] .wg-corpo, .wg[data-tipo="eventos"] .wg-corpo { overflow:auto; display:block; min-height:240px; }
.wg[data-tipo="minigrafico"] .wg-corpo { min-height:210px; }
.wg[data-tipo="erro"] .wg-corpo, .wg[data-tipo="desvio"] .wg-corpo, .wg[data-tipo="histograma"] .wg-corpo { min-height:260px; }
/* botão ⋯ do cartão: discreto, sempre no mesmo canto */
.wg-menu { position:absolute; top:4px; right:4px; z-index:6; width:34px; height:34px; border-radius:50%;
           border:1px solid transparent; background:transparent; color:var(--texto-suave); cursor:pointer; opacity:.55; }
.wg:hover .wg-menu, .wg-menu:focus, .wg-menu:hover { opacity:1; border-color:var(--borda); background:var(--superficie); color:var(--texto); }

/* ---------- espaço vazio (placeholder tracejado) ---------- */
.slot-wrap { position:relative; grid-column:span 4; min-height:240px; display:flex; }
.slot-btn { flex:1; border:2.5px dashed var(--borda-esfera); border-radius:18px; background:transparent;
            color:var(--texto-suave); display:flex; flex-direction:column; align-items:center; justify-content:center;
            gap:10px; font-size:18px; font-weight:600; cursor:pointer; }
.slot-btn i { font-size:44px; }
.slot-btn:hover, .slot-btn:focus { border-color:#2ecc71; color:var(--texto); background:rgba(46,204,113,.06); }
.slot-minbtn { position:absolute; top:10px; right:10px; width:34px; height:34px; border-radius:50%;
               border:1px solid var(--borda); background:var(--superficie); color:var(--texto-suave); cursor:pointer; }
.slot-minbtn:hover { color:var(--texto); }
.slot-wrap.min { grid-column:1 / -1; min-height:0; justify-self:start; }
.slot-wrap.min .slot-btn { flex:none; width:56px; height:56px; border-radius:50%; }
.slot-wrap.min .slot-btn i { font-size:22px; }

/* ---------- gráfico temporal: espaço fixo, grande, embaixo ---------- */
.grafico-slot { margin-top:16px; }
.grafico-slot .wg { grid-column:auto; }
.grafico-slot .wg-corpo { min-height:clamp(280px, 45vh, 520px); }
.slot-grafico { width:100%; min-height:clamp(200px, 32vh, 360px); border:2.5px dashed var(--borda-esfera);
                border-radius:18px; background:transparent; color:var(--texto-suave); font-size:18px; font-weight:600;
                cursor:pointer; display:flex; align-items:center; justify-content:center; gap:12px; }
.slot-grafico:hover { border-color:#2ecc71; color:var(--texto); background:rgba(46,204,113,.06); }
.slot-grafico.min { width:auto; min-height:0; padding:10px 18px; border-radius:999px; font-size:14px; }

/* tablet: 6 colunas — três cartões médios lado a lado */
@media (max-width: 1099px) {
  .grade { grid-template-columns:repeat(6, minmax(0, 1fr)); }
  .wg[data-w="3"] { grid-column:span 3; } .wg[data-w="4"] { grid-column:span 2; }
  .wg[data-w="6"] { grid-column:span 3; } .wg[data-w="12"] { grid-column:span 6; }
  .slot-wrap { grid-column:span 2; }
}
/* celular: uma coluna, tudo na largura total, na mesma ordem */
@media (max-width: 639px) {
  .grade { grid-template-columns:minmax(0, 1fr); }
  .wg[data-w] { grid-column:1 / -1; }
  .slot-wrap { grid-column:1 / -1; min-height:150px; }
  .wg[data-tipo="esfera"] .wg-corpo { min-height:0; }
  .btn-icone { width:40px; height:40px; font-size:16px; }
  .logo-laser, .logo-img { width:64px; height:64px; }
  .logo-laser::after { font-size:9px; letter-spacing:2px; }
  .topbar { top:12px; left:12px; right:12px; }
  .tela-home { padding-top:96px; }
}
.slot-wrap.min { grid-column:1 / -1; }

/* ---------- janela de opções: galeria de prévias ---------- */
.mod-sec { font-size:13px; font-weight:700; letter-spacing:.04em; text-transform:uppercase; color:var(--texto-suave); margin:6px 0; }
.mod-dica { font-size:14px; color:var(--texto-suave); margin-bottom:14px; }
.mod-botoes { display:flex; gap:8px; flex-wrap:wrap; margin-top:14px; }
.mod-rodape { display:flex; justify-content:space-between; align-items:center; flex-wrap:wrap; gap:8px; margin-top:16px;
              padding-top:12px; border-top:1px solid var(--borda); }
.opt-grade { display:grid; grid-template-columns:repeat(auto-fill, minmax(230px, 1fr)); gap:14px; }
.opt-tile { border:1.5px solid var(--borda); border-radius:14px; background:var(--superficie); padding:10px; cursor:pointer;
            display:flex; flex-direction:column; gap:6px; }
.opt-tile:hover { border-color:#2ecc71; box-shadow:0 0 0 2px rgba(46,204,113,.25); }
.opt-tile.atual { border-color:var(--texto-suave); }
.opt-titulo { font-weight:700; }
.opt-prev { position:relative; height:170px; overflow:hidden; pointer-events:none; display:flex; flex-direction:column; }
.opt-prev > .gauge-host { height:100%; }
.opt-prev > .kpi-host, .opt-prev > .sema-host, .opt-prev > .barra-host, .opt-prev > .velo-host { flex:1 1 auto; }
.opt-desc { font-size:12px; color:var(--texto-suave); line-height:1.35; }

/* ---------- representações desenhadas no navegador ---------- */
.velho { opacity:.4; }
.kpi-host, .barra-host, .velo-host, .sema-host { container-type:inline-size; }
.kpi { height:100%; min-height:130px; display:flex; flex-direction:column; align-items:center; justify-content:center; gap:8px;
       border:4px solid var(--alerta-borda, transparent); border-radius:18px; background:var(--alerta-fundo, transparent);
       padding:12px; text-align:center; }
.kpi-valor { font-weight:900; line-height:1; font-size:48px; font-size:clamp(34px, 22cqw, 120px); }
.kpi-un { font-size:.38em; font-weight:700; margin-left:.25em; color:var(--texto-suave); }
.kpi-status { display:flex; align-items:center; gap:8px; font-weight:700; font-size:clamp(13px, 5cqw, 22px); }
.kpi-dot { width:.8em; height:.8em; border-radius:50%; display:inline-block; }
.kpi-faixa { color:var(--texto-suave); font-size:clamp(11px, 4cqw, 16px); }
.barra { border:3px solid var(--alerta-borda, transparent); border-radius:16px; background:var(--alerta-fundo, transparent);
         padding:14px 16px 12px; width:100%; }
.barra-topo { display:flex; justify-content:space-between; align-items:baseline; gap:10px; flex-wrap:wrap; margin-bottom:14px; }
.barra-num { font-weight:900; line-height:1; font-size:28px; font-size:clamp(22px, 8cqw, 44px); }
.barra-rot { font-weight:700; }
.barra-trilha { position:relative; height:22px; border-radius:11px; background:var(--trilha); margin:6px 22px 0; }
.barra-trilha .z { position:absolute; top:0; bottom:0; opacity:.9; }
.barra-trilha .z.primeira { border-radius:11px 0 0 11px; }
.barra-trilha .z.ultima { border-radius:0 11px 11px 0; }
.barra-marca { position:absolute; top:-6px; bottom:-6px; width:6px; margin-left:-3px; border-radius:3px;
               background:var(--ponteiro); box-shadow:0 0 8px rgba(0,0,0,.55); }
.barra-escala { position:relative; height:20px; margin:8px 22px 0; font-size:12px; color:var(--texto-suave); }
.barra-escala span { position:absolute; transform:translateX(-50%); white-space:nowrap; }
.velo { border:3px solid var(--alerta-borda, transparent); border-radius:16px; background:var(--alerta-fundo, transparent);
        padding:10px 12px 12px; width:100%; text-align:center; }
.velo svg { width:100%; height:auto; display:block; }
.velo-num { font-weight:900; line-height:1; font-size:30px; font-size:clamp(24px, 12cqw, 52px); margin-top:-6px; }
.velo-rot { font-weight:700; font-size:clamp(12px, 4.5cqw, 18px); margin-top:4px; }
.sema { height:100%; min-height:130px; display:flex; flex-direction:column; align-items:center; justify-content:center; gap:10px;
        border:3px solid var(--alerta-borda, transparent); border-radius:18px; background:var(--alerta-fundo, transparent);
        padding:12px; text-align:center; }
.sema-luz { width:clamp(60px, 42cqw, 170px); aspect-ratio:1 / 1; border-radius:50%; border:4px solid rgba(255,255,255,.25); }
.sema-rot { font-weight:800; font-size:clamp(16px, 7cqw, 30px); }
.sema-num { color:var(--texto-suave); font-size:clamp(12px, 5cqw, 20px); }

/* ---------- janela de opções: botões de escolha ---------- */
.seg { display:inline-flex; flex-wrap:wrap; gap:6px; }
.seg-btn { border:1.5px solid var(--borda); background:var(--superficie); color:var(--texto); border-radius:999px;
           padding:7px 16px; cursor:pointer; font-size:14px; }
.seg-btn:hover { border-color:var(--texto-suave); }
.seg-btn.on { border-color:#2ecc71; background:rgba(46,204,113,.14); font-weight:700; }
.mod-btn { border:1.5px solid var(--borda); background:var(--superficie); color:var(--texto); border-radius:10px;
           padding:7px 14px; cursor:pointer; font-size:14px; }
.mod-btn:hover { border-color:var(--texto-suave); }
.mod-btn.perigo { border-color:#e74c3c; color:#e74c3c; }
.mod-btn:disabled { opacity:.4; cursor:not-allowed; }
.mod-link { background:none; border:none; color:var(--texto-suave); text-decoration:underline; cursor:pointer; font-size:13px; }
.opt-tile { user-select:none; -webkit-user-select:none; }

/* toque: sem o atraso de ~300 ms do duplo-toque e sem o clarão cinza ao tocar */
html { touch-action:manipulation; -webkit-tap-highlight-color:transparent; }
button, .home-tile, .opt-tile, .btn-icone, .slot-btn, .slot-grafico, .wg-menu { touch-action:manipulation; }
/* em telas de toque, os gráficos não interceptam o dedo: a página rola normalmente por cima deles */
@media (pointer: coarse) { .js-plotly-plot .nsewdrag, .js-plotly-plot .draglayer { pointer-events:none; } }
'''

JS_EXTRA = r'''
(function () {
  var SD = window.SensorDash;
  if (!SD) { return; }
  var clamp = SD.clamp, fmt = SD.fmt;
  window.__CORES = __CORES__;      // cor de destaque de cada tipo (usada na navegação, no navegador)

  function h(tag, cls, parent, txt) {
    var e = document.createElement(tag);
    if (cls) { e.className = cls; }
    if (txt !== undefined) { e.textContent = txt; }
    if (parent) { parent.appendChild(e); }
    return e;
  }
  function setT(o, chave, node, txt) {
    if (o.t[chave] !== txt) { node.textContent = txt; o.t[chave] = txt; }
  }
  // mesmo comportamento da esfera: verde estático | amarelo piscando | vermelho piscando
  function aplicarAlerta(raiz, status, onda) {
    var borda, fundo = 0;
    if (status === 'normal') { borda = 'rgba(46,204,113,1)'; }
    else if (status === 'atencao') { borda = 'rgba(241,196,15,' + (0.15 + 0.85 * onda).toFixed(3) + ')'; }
    else { borda = 'rgba(231,76,60,1)'; fundo = (0.12 + 0.35 * onda).toFixed(3); }
    raiz.style.setProperty('--alerta-borda', borda);
    raiz.style.setProperty('--alerta-fundo', 'rgba(231,76,60,' + fundo + ')');
  }
  function avancar(o, e, dt) {          // suavização do valor e fase do piscar
    if (o.valor === null) { o.valor = e.valor; o.pct = e.pct; o.periodo = e.periodo; }
    var k = 1 - Math.exp(-dt / 0.15);
    o.valor += (e.valor - o.valor) * k;
    o.pct += (e.pct - o.pct) * k;
    o.periodo += (e.periodo - o.periodo) * k;
    o.fase = (o.fase + dt / Math.max(0.1, o.periodo)) % 1;
    return 0.5 + 0.5 * Math.cos(2 * Math.PI * o.fase);
  }

  // ---------- selo da fonte de dados (simulação / Arduino) ----------
  window.__aoEstado = function (d) {
    var b = document.getElementById('badge-fonte');
    if (!b) { return; }
    var s = d.serial || {}, txt, cls;
    if (d.fonte === 'arduino') {
      txt = s.conectado ? 'Arduino • ' + s.porta : 'Arduino desconectado';
      cls = s.conectado ? 'ok' : 'erro';
    } else { txt = 'Simulação'; cls = 'sim'; }
    if (b.getAttribute('data-txt') !== txt) {
      b.textContent = txt; b.setAttribute('data-txt', txt); b.className = 'badge-fonte ' + cls;
    }
  };

  // ---------- valor grande ----------
  function criarKPI(host, sid) {
    while (host.firstChild) { host.removeChild(host.firstChild); }
    var raiz = h('div', 'kpi', host);
    var v = h('div', 'kpi-valor', raiz);
    var num = h('span', 'kpi-num', v, '--'), un = h('span', 'kpi-un', v, '');
    var st = h('div', 'kpi-status', raiz);
    var dot = h('span', 'kpi-dot', st), rot = h('span', 'kpi-rot', st, '');
    var faixa = h('div', 'kpi-faixa', raiz, '');
    return { host: host, sid: sid, raiz: raiz, num: num, un: un, dot: dot, rot: rot, faixa: faixa,
             valor: null, pct: 0, periodo: 1, fase: 0, t: {} };
  }
  function quadroKPI(k, e, dt) {
    var onda = avancar(k, e, dt), cor = SD.COR_STATUS[e.status];
    setT(k, 'num', k.num, k.valor.toFixed(1));
    setT(k, 'un', k.un, e.unidade ? ' ' + e.unidade : '');
    k.num.style.color = cor;
    setT(k, 'rot', k.rot, SD.ROT_STATUS[e.status] + (e.velho ? ' · sem sinal' : ''));
    k.dot.style.background = cor;
    k.dot.style.opacity = e.status === 'atencao' ? (0.2 + 0.8 * onda).toFixed(3) : 1;
    setT(k, 'faixa', k.faixa, 'Faixa ' + fmt(e.op_min) + ' – ' + fmt(e.op_max) + (e.unidade ? ' ' + e.unidade : ''));
    aplicarAlerta(k.raiz, e.status, onda);
    k.raiz.classList.toggle('velho', !!e.velho);
  }

  // ---------- barra com zonas ----------
  var COR_ZONAS = ['#e74c3c', '#f1c40f', '#2ecc71', '#f1c40f', '#e74c3c'];
  function criarBarra(host, sid) {
    while (host.firstChild) { host.removeChild(host.firstChild); }
    var raiz = h('div', 'barra', host);
    var topo = h('div', 'barra-topo', raiz);
    var num = h('span', 'barra-num', topo, '--'), rot = h('span', 'barra-rot', topo, '');
    var trilha = h('div', 'barra-trilha', raiz);
    var zonas = COR_ZONAS.map(function (c, i) {
      var z = h('div', 'z' + (i === 0 ? ' primeira' : '') + (i === 4 ? ' ultima' : ''), trilha);
      z.style.background = c; return z;
    });
    var marca = h('div', 'barra-marca', trilha);
    var esc = h('div', 'barra-escala', raiz);
    var sMin = h('span', '', esc, ''), sLo = h('span', '', esc, ''), sHi = h('span', '', esc, ''), sMax = h('span', '', esc, '');
    sMin.style.left = '0%'; sMax.style.left = '100%';
    return { host: host, sid: sid, raiz: raiz, num: num, rot: rot, zonas: zonas, marca: marca,
             sMin: sMin, sLo: sLo, sHi: sHi, sMax: sMax, valor: null, pct: 0, periodo: 1, fase: 0, t: {}, chave: '' };
  }
  function quadroBarra(b, e, dt) {
    var onda = avancar(b, e, dt), un = e.unidade ? ' ' + e.unidade : '';
    setT(b, 'num', b.num, b.valor.toFixed(1) + un);
    b.num.style.color = SD.COR_STATUS[e.status];
    setT(b, 'rot', b.rot, SD.ROT_STATUS[e.status] + (e.velho ? ' · sem sinal' : ''));
    var pLo = e.pct_op_min, pHi = e.pct_op_max, m = Math.max(0, (pHi - pLo) * e.margem_pct / 100);
    var cortes = [0, pLo, pLo + m, pHi - m, pHi, 1], chave = cortes.join(',');
    if (chave !== b.chave) {
      b.chave = chave;
      for (var i = 0; i < 5; i++) {
        b.zonas[i].style.left = (cortes[i] * 100) + '%';
        b.zonas[i].style.width = (Math.max(0, cortes[i + 1] - cortes[i]) * 100) + '%';
      }
      b.sLo.style.left = (pLo * 100) + '%'; b.sHi.style.left = (pHi * 100) + '%';
    }
    b.marca.style.left = (clamp(b.pct, 0, 1) * 100) + '%';
    setT(b, 'smin', b.sMin, fmt(e.escala_min)); setT(b, 'smax', b.sMax, fmt(e.escala_max));
    setT(b, 'slo', b.sLo, fmt(e.op_min)); setT(b, 'shi', b.sHi, fmt(e.op_max));
    aplicarAlerta(b.raiz, e.status, onda);
    b.raiz.classList.toggle('velho', !!e.velho);
  }

  // ---------- velocímetro de meia-lua ----------
  var VC = 120, VY = 128, VR = 92;
  function vPonto(p, r) {
    var a = (180 + p * 180) * Math.PI / 180;
    return [VC + r * Math.cos(a), VY + r * Math.sin(a)];
  }
  function vArco(p1, p2, r) {
    if (p2 - p1 < 0.0008) { return ''; }
    var a = vPonto(p1, r), b = vPonto(p2, r);
    return 'M ' + a[0].toFixed(2) + ' ' + a[1].toFixed(2) + ' A ' + r + ' ' + r + ' 0 0 1 ' +
           b[0].toFixed(2) + ' ' + b[1].toFixed(2);
  }
  function criarVelo(host, sid) {
    while (host.firstChild) { host.removeChild(host.firstChild); }
    var raiz = h('div', 'velo', host);
    var svg = SD.el('svg', { viewBox: '0 0 240 150' }, null);
    raiz.appendChild(svg);
    SD.css(SD.el('path', { fill: 'none', 'stroke-width': 16, d: vArco(0, 1, VR) }, svg), { stroke: 'var(--trilha)' });
    var zonas = COR_ZONAS.map(function (c) {
      return SD.el('path', { fill: 'none', 'stroke-width': 16, stroke: c, opacity: 0.95, d: '' }, svg);
    });
    var agulha = SD.el('g', {}, svg);
    SD.css(SD.el('line', { x1: VC, y1: VY, x2: VC + VR - 8, y2: VY, 'stroke-width': 4, 'stroke-linecap': 'round' }, agulha),
           { stroke: 'var(--ponteiro)' });
    SD.css(SD.el('circle', { cx: VC, cy: VY, r: 9 }, svg), { fill: 'var(--ponteiro)' });
    var tMin = SD.el('text', { x: VC - VR, y: VY + 18, 'text-anchor': 'middle', 'font-size': 12 }, svg);
    var tMax = SD.el('text', { x: VC + VR, y: VY + 18, 'text-anchor': 'middle', 'font-size': 12 }, svg);
    SD.css(tMin, { fill: 'var(--texto-suave)' }); SD.css(tMax, { fill: 'var(--texto-suave)' });
    var num = h('div', 'velo-num', raiz, '--'), rot = h('div', 'velo-rot', raiz, '');
    return { host: host, sid: sid, raiz: raiz, zonas: zonas, agulha: agulha, tMin: tMin, tMax: tMax, num: num, rot: rot,
             valor: null, pct: 0, periodo: 1, fase: 0, t: {}, chave: '' };
  }
  function quadroVelo(v, e, dt) {
    var onda = avancar(v, e, dt), un = e.unidade ? ' ' + e.unidade : '';
    var pLo = e.pct_op_min, pHi = e.pct_op_max, m = Math.max(0, (pHi - pLo) * e.margem_pct / 100);
    var cortes = [0, pLo, pLo + m, pHi - m, pHi, 1], chave = cortes.join(',');
    if (chave !== v.chave) {
      v.chave = chave;
      for (var i = 0; i < 5; i++) { v.zonas[i].setAttribute('d', vArco(cortes[i], cortes[i + 1], VR)); }
    }
    v.agulha.setAttribute('transform', 'rotate(' + (180 + clamp(v.pct, 0, 1) * 180).toFixed(2) + ' ' + VC + ' ' + VY + ')');
    setT(v, 'num', v.num, v.valor.toFixed(1) + un);
    v.num.style.color = SD.COR_STATUS[e.status];
    setT(v, 'rot', v.rot, SD.ROT_STATUS[e.status] + (e.velho ? ' · sem sinal' : ''));
    setT(v, 'tmin', v.tMin, fmt(e.escala_min)); setT(v, 'tmax', v.tMax, fmt(e.escala_max));
    aplicarAlerta(v.raiz, e.status, onda);
    v.raiz.classList.toggle('velho', !!e.velho);
  }

  // ---------- semáforo ----------
  function criarSema(host, sid) {
    while (host.firstChild) { host.removeChild(host.firstChild); }
    var raiz = h('div', 'sema', host);
    var luz = h('div', 'sema-luz', raiz), rot = h('div', 'sema-rot', raiz, ''), num = h('div', 'sema-num', raiz, '');
    return { host: host, sid: sid, raiz: raiz, luz: luz, rot: rot, num: num,
             valor: null, pct: 0, periodo: 1, fase: 0, t: {} };
  }
  function quadroSema(s, e, dt) {
    var onda = avancar(s, e, dt), cor = SD.COR_STATUS[e.status];
    s.luz.style.background = cor;
    s.luz.style.boxShadow = '0 0 34px ' + cor;
    s.luz.style.opacity = e.status === 'normal' ? 1 : (e.status === 'atencao' ? (0.2 + 0.8 * onda) : (0.35 + 0.65 * onda)).toFixed(3);
    setT(s, 'rot', s.rot, SD.ROT_STATUS[e.status] + (e.velho ? ' · sem sinal' : ''));
    s.rot.style.color = cor;
    setT(s, 'num', s.num, s.valor.toFixed(1) + (e.unidade ? ' ' + e.unidade : ''));
    aplicarAlerta(s.raiz, e.status, onda);
    s.raiz.classList.toggle('velho', !!e.velho);
  }

  var velos = new Map(), semas = new Map();
  var kpis = new Map(), barras = new Map();
  function varrer(sel, mapa, criar, quadro, est, dt) {
    var hosts = document.querySelectorAll(sel);
    for (var i = 0; i < hosts.length; i++) {
      var host = hosts[i], sid = host.getAttribute('data-sid'), e = est[sid];
      if (!e || !SD.naTela(host)) { continue; }
      var o = mapa.get(host);
      if (!o || o.sid !== sid || host.firstChild !== o.raiz) { o = criar(host, sid); mapa.set(host, o); }
      quadro(o, e, dt);
    }
    mapa.forEach(function (o, hh) { if (!hh.isConnected) { mapa.delete(hh); } });
  }
  var ultimoT = 0;
  function laco(ts) {
    requestAnimationFrame(laco);
    var dt = (ts - ultimoT) / 1000;
    if (document.hidden) { ultimoT = ts; return; }
    if (dt < 0.04) { return; }
    ultimoT = ts; dt = Math.min(dt, 0.25);
    var est = SD.estado().sensores;
    varrer('.kpi-host', kpis, criarKPI, quadroKPI, est, dt);
    varrer('.barra-host', barras, criarBarra, quadroBarra, est, dt);
    varrer('.velo-host', velos, criarVelo, quadroVelo, est, dt);
    varrer('.sema-host', semas, criarSema, quadroSema, est, dt);
  }
  requestAnimationFrame(laco);


  // =====================================================================
  //  Cliques da tela de detalhe: qualquer elemento com data-acao envia a sua ação ao servidor
  //  pelo campo oculto #acao-in. Não depende de n_clicks nem de componentes que aparecem e somem
  //  (o Dash só dispara um callback quando TODAS as suas entradas existem na tela).
  // =====================================================================
  function enviarAcao(obj) {
    var inp = document.getElementById('acao-in');
    if (!inp) { return; }
    obj.t = Date.now();                                  // garante que cada toque é um valor novo
    var setter = Object.getOwnPropertyDescriptor(window.HTMLInputElement.prototype, 'value').set;
    setter.call(inp, JSON.stringify(obj));
    inp.dispatchEvent(new Event('input', { bubbles: true }));
  }
  document.addEventListener('click', function (ev) {
    var a = ev.target && ev.target.closest ? ev.target.closest('[data-acao]') : null;
    if (!a || a.disabled) { return; }
    var obj;
    try { obj = JSON.parse(a.getAttribute('data-acao')); } catch (x) { return; }
    enviarAcao(obj);
  });
})();
'''

INDEX_TEMPLATE = '''<!DOCTYPE html>
<html data-bs-theme="dark">
<head>
{%metas%}
<title>{%title%}</title>
{%favicon%}
{%css%}
<style>/*CSS*/</style>
<script>/*JS*/</script>
</head>
<body>
{%app_entry%}
<footer>
{%config%}
{%scripts%}
{%renderer%}
</footer>
</body>
</html>
'''


def cores_grafico(tema):
    if tema == 'light':
        return {'tick': '#555', 'legenda': '#333', 'grade': '#dee2e6', 'medido': '#212529'}
    return {'tick': '#888', 'legenda': '#ccc', 'grade': '#333', 'medido': '#ffffff'}


# ============================================================
# 8. GRÁFICOS E TABELAS
# ============================================================
def interpolar_cor(c1, c2, f):
    r1, g1, b1 = int(c1[1:3], 16), int(c1[3:5], 16), int(c1[5:7], 16)
    r2, g2, b2 = int(c2[1:3], 16), int(c2[3:5], 16), int(c2[5:7], 16)
    return f'rgb({int(r1*(1-f)+r2*f)},{int(g1*(1-f)+g2*f)},{int(b1*(1-f)+b2*f)})'


def _eixo(c, titulo=None, grade=False, hora=False):
    d = dict(showgrid=grade, zeroline=False, tickfont=dict(color=c['tick'], size=10))
    if grade:
        d['gridcolor'] = c['grade']
    if titulo:
        d['title'] = dict(text=titulo, font=dict(color=c['tick'], size=12))
    if hora:
        d['tickformat'] = '%H:%M:%S'
    return d


def _rgba(hexcor, a):
    return f'rgba({int(hexcor[1:3], 16)},{int(hexcor[3:5], 16)},{int(hexcor[5:7], 16)},{a})'


def _layout_base(s, c, titulo=None, cor_titulo=None, legenda=False, **extra):
    d = dict(paper_bgcolor='rgba(0,0,0,0)', plot_bgcolor='rgba(0,0,0,0)',
             margin=dict(t=46 if (titulo or legenda) else 20, b=36, l=46, r=14),
             showlegend=legenda, uirevision=s['id'], dragmode=False)
    if legenda:   # legenda acima do gráfico, dentro da margem superior (não encosta em nada)
        d['legend'] = dict(font=dict(color=c['legenda'], size=11), orientation='h',
                           yanchor='bottom', y=1.02, xanchor='left', x=0)
    if titulo:
        d['title'] = dict(text=titulo, font=dict(color=cor_titulo or c['legenda'], size=14), x=0.01, y=0.97)
    d.update(extra)
    return d


def fig_principal(s, tempos, esperado, previsto, medido, c, estilo='area'):
    cores = TIPOS[s['tipo']]
    fig = go.Figure()
    if estilo == 'area':
        # uma única área preenchida (antes eram dezenas de faixas: pesado demais para o tablet)
        fig.add_trace(go.Scatter(x=tempos, y=medido, mode='lines', name='Medido', fill='tozeroy',
                                 fillcolor=_rgba(cores['cor_destaque'], 0.35),
                                 line=dict(color=cores['cor_destaque'], width=2)))
    elif estilo == 'barras':
        fig.add_trace(go.Bar(x=tempos, y=medido, name='Medido', marker_color=cores['cor_destaque']))
    elif estilo == 'pontos':
        fig.add_trace(go.Scatter(x=tempos, y=medido, mode='markers', name='Medido',
                                 marker=dict(color=cores['cor_destaque'], size=7)))
    else:
        fig.add_trace(go.Scatter(x=tempos, y=medido, mode='lines', name='Medido',
                                 line=dict(color=cores['cor_destaque'], width=3)))
    fig.add_trace(go.Scatter(x=tempos, y=esperado, mode='lines', name='Centro da faixa',
                             line=dict(color=cores['cor_destaque'], width=3)))
    fig.add_trace(go.Scatter(x=tempos, y=previsto, mode='lines', name='Suavizado',
                             line=dict(color=cores['cor_secundaria'], width=2.5, dash='dash')))
    for limite in (s['op_min'], s['op_max']):          # limites da faixa de operação
        fig.add_shape(type='line', xref='paper', x0=0, x1=1, yref='y', y0=limite, y1=limite,
                      line=dict(color='#f1c40f', width=1.5, dash='dot'))
    fig.update_layout(**_layout_base(
        s, c, legenda=True, xaxis=_eixo(c, hora=True),
        yaxis=_eixo(c, f"Valor ({s['unidade']})" if s['unidade'] else 'Valor', grade=True)))
    return fig


def fig_erro(s, tempos, erro, c, estilo='barras'):
    cores = TIPOS[s['tipo']]
    fig = go.Figure()
    if estilo == 'linha':
        fig.add_trace(go.Scatter(x=tempos, y=erro, mode='lines', name='Erro',
                                 line=dict(color=cores['cor_destaque'], width=2)))
    else:
        fig.add_trace(go.Bar(x=tempos, y=erro, marker_color=cores['cor_destaque'], name='Erro'))
    fig.update_layout(**_layout_base(s, c, titulo='Erro (Medido − Centro da faixa)', cor_titulo=cores['cor_destaque'],
                                     xaxis=_eixo(c, hora=True), yaxis=_eixo(c, grade=True)))
    return fig


def fig_esforco(s, tempos, esforco, c, estilo='area'):
    cores = TIPOS[s['tipo']]
    fig = go.Figure()
    kw = dict(fill='tozeroy', fillcolor='rgba(128,128,128,0.15)') if estilo != 'linha' else {}
    fig.add_trace(go.Scatter(x=tempos, y=esforco, mode='lines', name='Desvio',
                             line=dict(color=cores['cor_secundaria'], width=2), **kw))
    fig.update_layout(**_layout_base(s, c, titulo='Desvio (100 % = no limite)', cor_titulo=cores['cor_secundaria'],
                                     xaxis=_eixo(c, hora=True), yaxis=_eixo(c, grade=True)))
    return fig


def fig_histograma(s, valores, c):
    cores = TIPOS[s['tipo']]
    fig = go.Figure()
    fig.add_trace(go.Histogram(x=valores, nbinsx=15, marker_color=cores['cor_destaque'], name='Leituras'))
    for limite in (s['op_min'], s['op_max']):
        fig.add_shape(type='line', xref='x', x0=limite, x1=limite, yref='paper', y0=0, y1=1,
                      line=dict(color='#f1c40f', width=1.5, dash='dot'))
    un = f" ({s['unidade']})" if s['unidade'] else ''
    fig.update_layout(**_layout_base(s, c, titulo='Distribuição dos valores', cor_titulo=cores['cor_destaque'],
                                     xaxis=_eixo(c, f'Valor{un}'), yaxis=_eixo(c, 'Contagem', grade=True),
                                     bargap=0.05))
    return fig


def fig_mini(s, tempos, valores, c):
    """Tendência recente: uma linha com o último ponto destacado e a faixa de operação."""
    cores = TIPOS[s['tipo']]
    xs, ys = tempos[-30:], valores[-30:]
    fig = go.Figure()
    fig.add_trace(go.Scatter(x=xs, y=ys, mode='lines', name='Medido',
                             line=dict(color=cores['cor_destaque'], width=2.5)))
    fig.add_trace(go.Scatter(x=xs[-1:], y=ys[-1:], mode='markers', name='Agora',
                             marker=dict(color=cores['cor_destaque'], size=9)))
    for limite in (s['op_min'], s['op_max']):
        fig.add_shape(type='line', xref='paper', x0=0, x1=1, yref='y', y0=limite, y1=limite,
                      line=dict(color='#f1c40f', width=1, dash='dot'))
    eixo_x = _eixo(c, hora=True)
    eixo_x['nticks'] = 3
    eixo_y = _eixo(c, grade=True)
    eixo_y['nticks'] = 4
    fig.update_layout(**_layout_base(s, c, xaxis=eixo_x, yaxis=eixo_y, margin=dict(t=10, b=28, l=44, r=12)))
    return fig


def figura_widget(w, s, tema):
    """Figura de um widget gráfico (ou None para os demais tipos)."""
    c = cores_grafico(tema)
    tipo = w['tipo']
    estilo = w.get('estilo') or _estilo_valido(tipo, None)
    tempos, esp, prv, med, err, esf = gerar_dados_stream(s['id'])
    if tipo == 'grafico':
        return fig_principal(s, tempos, esp, prv, med, c, estilo)
    if tipo == 'erro':
        return fig_erro(s, tempos, err, c, estilo)
    if tipo == 'desvio':
        return fig_esforco(s, tempos, esf, c, estilo)
    if tipo == 'histograma':
        hist = snapshot(s['id'], com_historico=True)['hist']
        return fig_histograma(s, [p['v'] for p in hist] or [s['valor']], c)
    if tipo == 'minigrafico':
        return fig_mini(s, tempos, med, c)
    return None


def consultar_eventos_sensor(sid, limite=15):
    with _DB_LOCK:
        con = _conectar()
        try:
            return con.execute('SELECT ts, tipo, detalhe FROM eventos WHERE sensor_id = ? ORDER BY ts DESC LIMIT ?',
                               (sid, int(limite))).fetchall()
        finally:
            con.close()


def tabela_eventos_sensor(sid):
    evs = consultar_eventos_sensor(sid)
    if not evs:
        return html.Div('Nenhum evento registrado para este sensor.',
                        style={'color': 'var(--texto-suave)', 'padding': '8px'})
    linhas = []
    for ts, tipo, det in evs:
        cor = STATUS_COR.get(_status_do_evento(det), 'var(--texto)') if tipo == 'status' else 'var(--texto)'
        linhas.append(html.Tr([html.Td(fmt_ts(ts), style={'whiteSpace': 'nowrap'}),
                               html.Td(det, style={'color': cor})]))
    return dbc.Table([html.Thead(html.Tr([html.Th('Data/hora'), html.Th('Evento')])), html.Tbody(linhas)],
                     responsive=True, hover=True, size='sm', className='mb-0')


def conteudo_html(w, s):
    """Conteúdo dos widgets que não são gráficos Plotly nem desenhados no navegador."""
    if w['tipo'] == 'metricas':
        return construir_metricas(s['id'])
    if w['tipo'] == 'eventos':
        return tabela_eventos_sensor(s['id'])
    return None


def construir_metricas(sid):
    s = snapshot(sid)
    est = estatisticas(sid)
    un = f" {s['unidade']}" if s['unidade'] else ''
    mn, mx, md = est if est else (None, None, None)

    def fmt(x):
        return '--' if x is None else f'{x:.1f}{un}'

    status, _ = avaliar(s['valor'], s)
    ultima = s['ultima'].strftime('%H:%M:%S') if s['ultima'] else '--'

    def item(icone, label, valor, cor='var(--texto)'):
        return html.Div([
            html.I(className=icone, style={'fontSize': '18px', 'color': 'var(--texto-suave)', 'marginRight': '10px'}),
            html.Span(label, style={'fontSize': '14px', 'color': 'var(--texto-suave)', 'marginRight': '8px'}),
            html.Span(valor, style={'fontSize': '18px', 'fontWeight': 'bold', 'color': cor}),
        ], style={'display': 'flex', 'alignItems': 'center', 'flexWrap': 'wrap', 'marginBottom': '12px'})

    return html.Div([
        item('fa-solid fa-arrow-down', 'Mínimo:', fmt(mn)),
        item('fa-solid fa-arrow-up', 'Máximo:', fmt(mx)),
        item('fa-solid fa-chart-line', 'Média:', fmt(md)),
        item('fa-solid fa-circle-info', 'Status:', STATUS_ROTULO[status], STATUS_COR[status]),
        item('fa-solid fa-sliders', 'Faixa:', f"{s['op_min']:g} – {s['op_max']:g}{un}"),
        item('fa-solid fa-clock', 'Atualizado:', ultima),
    ], style={'marginTop': '20px', 'height': '100%', 'display': 'flex',
              'flexDirection': 'column', 'justifyContent': 'space-around'})


def _status_do_evento(detalhe):
    try:
        depois = detalhe.split('→')[1].strip().split(' ')[0]
    except IndexError:
        return None
    for k, rot in STATUS_ROTULO.items():
        if rot == depois:
            return k
    return None


def fig_relatorio(ids, rel, c):
    """Uma faixa por sensor, eixo de tempo compartilhado, faixa de operação e eventos de status."""
    vazio = go.Figure()
    vazio.update_layout(paper_bgcolor='rgba(0,0,0,0)', plot_bgcolor='rgba(0,0,0,0)', height=240,
                        xaxis=dict(visible=False), yaxis=dict(visible=False),
                        annotations=[dict(text='Sem dados no período selecionado', showarrow=False,
                                          font=dict(color=c['legenda'], size=16))])
    com_dados = [sid for sid in ids if rel['series'].get(sid)]
    if not com_dados:
        return vazio
    n = len(com_dados)
    titulos = []
    for sid in com_dados:
        nome, un = _nome_unidade(sid)
        titulos.append(f'{nome} ({un})' if un else nome)
    fig = make_subplots(rows=n, cols=1, shared_xaxes=True, vertical_spacing=min(0.08, 0.4 / n),
                        subplot_titles=titulos)
    bucket = rel['bucket']
    for i, sid in enumerate(com_dados, start=1):
        with LOCK:
            s = dict(_buscar(sid)) if _buscar(sid) else None
        cor = TIPOS[s['tipo']]['cor_destaque'] if s else '#adb5bd'
        pts = rel['series'][sid]
        xs = [datetime.fromtimestamp(p[0]) for p in pts]
        if bucket:                                    # faixa mín–máx de cada intervalo
            fig.add_trace(go.Scatter(x=xs, y=[p[3] for p in pts], mode='lines', line=dict(width=0),
                                     hoverinfo='skip', showlegend=False), row=i, col=1)
            fig.add_trace(go.Scatter(x=xs, y=[p[2] for p in pts], mode='lines', line=dict(width=0),
                                     fill='tonexty', fillcolor='rgba(128,128,128,0.25)',
                                     hoverinfo='skip', showlegend=False), row=i, col=1)
        fig.add_trace(go.Scatter(x=xs, y=[p[1] for p in pts], mode='lines', name=titulos[i - 1],
                                 line=dict(color=cor, width=2), showlegend=False), row=i, col=1)
        if s:
            fig.add_hrect(y0=s['op_min'], y1=s['op_max'], fillcolor='#2ecc71', opacity=0.08,
                          line_width=0, row=i, col=1)
            for lim in (s['op_min'], s['op_max']):
                fig.add_hline(y=lim, line=dict(color='#f1c40f', width=1, dash='dot'), row=i, col=1)
        # marcas de mudança de status na base de cada faixa
        base = min(p[2] for p in pts)
        marcas = [(ts, det) for ts, esid, tipo, det in rel['eventos'] if esid == sid and tipo == 'status']
        if marcas:
            fig.add_trace(go.Scatter(
                x=[datetime.fromtimestamp(ts) for ts, _ in marcas], y=[base] * len(marcas), mode='markers',
                marker=dict(symbol='triangle-up', size=10,
                            color=[STATUS_COR.get(_status_do_evento(d), '#adb5bd') for _, d in marcas]),
                text=[d for _, d in marcas], hoverinfo='text+x', showlegend=False), row=i, col=1)
    fig.update_layout(
        paper_bgcolor='rgba(0,0,0,0)', plot_bgcolor='rgba(0,0,0,0)', height=max(320, 260 * n),
        margin=dict(t=40, b=40, l=50, r=20), hovermode='x unified')
    fig.update_xaxes(showgrid=False, tickfont=dict(color=c['tick'], size=10))
    fig.update_yaxes(showgrid=True, gridcolor=c['grade'], zeroline=False, tickfont=dict(color=c['tick'], size=10))
    fig.update_annotations(font=dict(color=c['legenda'], size=13))
    return fig


def tabela_resumo(ids, resumo):
    cab = ['Sensor', 'Amostras', 'Mínimo', 'Máximo', 'Média', 'Desvio', 'Normal', 'Atenção', 'Problema', 'Primeira', 'Última']
    linhas = []
    for sid in ids:
        nome, un = _nome_unidade(sid)
        r = resumo.get(sid)
        if not r:
            linhas.append(html.Tr([html.Td(nome)] + [html.Td('—')] * (len(cab) - 1)))
            continue
        total = sum(r['status'].values()) or 1

        def pct(k, r=r, total=total):
            return f"{r['status'].get(k, 0) / total * 100:.1f} %"
        f = (lambda x, un=un: f'{x:.2f}{" " + un if un else ""}')
        linhas.append(html.Tr([
            html.Td(nome, style={'fontWeight': 'bold'}), html.Td(f"{r['n']}"),
            html.Td(f(r['min'])), html.Td(f(r['max'])), html.Td(f(r['media'])), html.Td(f(r['desvio'])),
            html.Td(pct('normal'), style={'color': STATUS_COR['normal']}),
            html.Td(pct('atencao'), style={'color': STATUS_COR['atencao']}),
            html.Td(pct('problema'), style={'color': STATUS_COR['problema']}),
            html.Td(fmt_ts(r['primeira'])), html.Td(fmt_ts(r['ultima'])),
        ]))
    return dbc.Table([html.Thead(html.Tr([html.Th(h) for h in cab])), html.Tbody(linhas)],
                     responsive=True, hover=True, size='sm')


def tabela_eventos(eventos):
    if not eventos:
        return html.Div('Nenhum evento no período.', style={'color': 'var(--texto-suave)'})
    linhas = []
    for ts, sid, tipo, det in eventos[:200]:
        nome = _nome_unidade(sid)[0] if sid else '—'
        cor = STATUS_COR.get(_status_do_evento(det), 'var(--texto)') if tipo == 'status' else 'var(--texto)'
        linhas.append(html.Tr([html.Td(fmt_ts(ts)), html.Td(nome), html.Td(tipo),
                               html.Td(det, style={'color': cor})]))
    cab = html.Thead(html.Tr([html.Th('Data/hora'), html.Th('Sensor'), html.Th('Tipo'), html.Th('Detalhe')]))
    nota = html.Div(f'Mostrando {min(len(eventos), 200)} eventos mais recentes (o export traz todos).',
                    className='small text-secondary mb-2') if len(eventos) >= 200 else None
    return html.Div([nota, dbc.Table([cab, html.Tbody(linhas)], responsive=True, hover=True, size='sm')])


# ============================================================
# 9. LAYOUT
# ============================================================
def _logo_arquivo():
    for nome in ('logo.png', 'logo.svg', 'logo.jpg', 'logo.jpeg', 'logo.webp'):
        if os.path.exists(os.path.join(BASE_DIR, 'assets', nome)):
            return '/assets/' + nome
    return None


def campo(rotulo, comp, md=4):
    return dbc.Col([dbc.Label(rotulo, className='small text-secondary mb-1'), comp], xs=6, md=md, className='mb-2')


def opcoes_tipos():
    return [{'label': v['rotulo'], 'value': k} for k, v in TIPOS.items()]


def opcoes_home():
    rot = {'esfera': 'Esfera', 'kpi': 'Valor bruto', 'barra': 'Barra com zonas',
           'velocimetro': 'Velocímetro meia-lua', 'semaforo': 'Semáforo'}
    return [{'label': rot[t], 'value': t} for t in HOME_TIPOS]


def opcoes_portas():
    ops = [{'label': 'Automática (detectar Arduino)', 'value': 'auto'}]
    vistos = {'auto'}
    for dev, desc in listar_portas():
        ops.append({'label': f'{dev} — {desc}' if desc else dev, 'value': dev})
        vistos.add(dev)
    atual = CONFIG.get('serial_porta', 'auto')
    if atual not in vistos:
        ops.append({'label': f'{atual} (não encontrada)', 'value': atual})
    return ops


def card_estilo():
    return {'backgroundColor': 'var(--superficie)', 'border': '1px solid var(--borda)'}


def linha_config(s, idx, total):
    sid = s['id']

    def num(fam, valor):
        return dbc.Input(id={'type': f'cfg-{fam}', 'id': sid}, class_name=f'cfg-{fam}',
                         type='number', value=valor, step='any')

    return html.Div(className='cfg-linha', **{'data-sid': sid}, children=[dbc.Card(dbc.CardBody([
        dbc.Row([
            dbc.Col(dbc.Switch(id={'type': 'cfg-vis', 'id': sid}, label='Visível', value=s['visivel']),
                    xs=6, md=2, className='mb-2'),
            dbc.Col(dbc.Input(id={'type': 'cfg-nome', 'id': sid}, type='text', value=s['nome']),
                    xs=12, md=4, className='mb-2'),
            dbc.Col(dbc.Select(id={'type': 'cfg-tipo', 'id': sid}, class_name='cfg-tipo',
                               options=opcoes_tipos(), value=s['tipo']),
                    xs=6, md=3, className='mb-2'),
            dbc.Col([
                dbc.Button(html.I(className='fa-solid fa-arrow-up'), id={'type': 'btn-up', 'id': sid},
                           size='sm', outline=True, color='secondary', disabled=idx == 0, className='me-1'),
                dbc.Button(html.I(className='fa-solid fa-arrow-down'), id={'type': 'btn-down', 'id': sid},
                           size='sm', outline=True, color='secondary', disabled=idx == total - 1, className='me-1'),
                dbc.Button(html.I(className='fa-solid fa-trash'), id={'type': 'btn-rem', 'id': sid},
                           size='sm', outline=True, color='danger'),
            ], xs=6, md=3, className='mb-2 text-end'),
        ], align='center'),
        dbc.Row([
            dbc.Col(html.Div(className='gauge-editor', **{'data-sid': sid}), xs=12, lg=5, className='mb-3'),
            dbc.Col(dbc.Row([
                campo('Unidade', dbc.Input(id={'type': 'cfg-un', 'id': sid}, class_name='cfg-un',
                                           type='text', value=s['unidade'])),
                campo('Escala mín.', num('emin', s['escala_min'])),
                campo('Escala máx.', num('emax', s['escala_max'])),
                campo('Limite inferior', num('opmin', s['op_min'])),
                campo('Limite superior', num('opmax', s['op_max'])),
                campo('Margem de alerta (%)', num('margem', s['margem_pct'])),
                campo('Canal serial (nome no Arduino)',
                      dbc.Input(id={'type': 'cfg-canal', 'id': sid}, type='text', value=s.get('canal', sid))),
                campo('Na tela inicial', dbc.Select(id={'type': 'cfg-home', 'id': sid}, options=opcoes_home(),
                                                    value=s.get('home_tipo', 'esfera'))),
            ], align='start'), xs=12, lg=7),
        ], align='center'),
    ]), className='mb-3', style=card_estilo())])


GRAF_CFG = {'displayModeBar': False}
GRAF_ABS = {'position': 'absolute', 'top': 0, 'left': 0, 'right': 0, 'bottom': 0}


def acao(**kw):
    """Atributo data-acao: o JavaScript envia esse JSON ao servidor quando o elemento é tocado.
    (Não usa n_clicks: o Dash só dispara callbacks cujas entradas existem TODAS na tela, e estes
    botões aparecem e somem conforme o estado.)"""
    return {'data-acao': json.dumps(kw, ensure_ascii=False, separators=(',', ':'))}


def _widget_da_id(s, wid):
    """Cartão (ou o gráfico fixo, wid == 'grafico') de um sensor."""
    if wid == 'grafico':
        g = s.get('grafico') or grafico_padrao()
        return {'id': 'grafico', 'tipo': 'grafico', 'w': 12, 'estilo': g.get('estilo')}
    return next((w for w in (s.get('layout') or []) if w['id'] == wid), None)


def corpo_widget(w, s, tema):
    tipo, wid, sid = w['tipo'], w['id'], s['id']
    if tipo in HOST_CLASSES:                                   # desenhado no navegador, ao vivo
        return html.Div(className=HOST_CLASSES[tipo], **{'data-sid': sid})
    if tipo in ('metricas', 'eventos'):
        return html.Div(conteudo_html(w, s), id={'type': 'wg-html', 'wid': wid})
    return dcc.Graph(id={'type': 'wg-graf', 'wid': wid}, figure=figura_widget(w, s, tema),
                     config=GRAF_CFG, style=GRAF_ABS)


def componente_card(w, s, tema, menu):
    """Cartão da grade. O único controle é o botão ⋯ (abre o menu do cartão)."""
    tipo, wid = w['tipo'], w['id']
    filhos = []
    if tipo not in SEM_TITULO:
        filhos.append(html.Div(WIDGETS[tipo]['rotulo'], className='wg-titulo'))
    filhos.append(html.Div(corpo_widget(w, s, tema), className='wg-corpo'))
    if menu:
        filhos.append(html.Button(html.I(className='fa-solid fa-ellipsis'), type='button', className='wg-menu',
                                  title='Opções deste cartão', **acao(a='abrir', modo='card', wid=wid)))
    return html.Div(className='wg', children=filhos,
                    **{'data-wid': wid, 'data-w': str(w['w']), 'data-tipo': tipo})


def slot_add(vazio):
    """Espaço vazio tracejado: 'normal' (grande, com −) ou 'min' (bolinha com +)."""
    if vazio == 'min':
        return html.Div(className='slot-wrap min', children=[
            html.Button(html.I(className='fa-solid fa-plus'), type='button', className='slot-btn',
                        title='Adicionar uma representação', **acao(a='abrir', modo='add'))])
    return html.Div(className='slot-wrap', children=[
        html.Button([html.I(className='fa-solid fa-plus'), html.Span('Adicionar')], type='button',
                    className='slot-btn', title='Escolher o que mostrar aqui', **acao(a='abrir', modo='add')),
        html.Button(html.I(className='fa-solid fa-minus'), type='button', className='slot-minbtn',
                    title='Minimizar este espaço', **acao(a='vazio', v='min'))])


def espaco_grafico(s, vazio, tema):
    """Espaço fixo e grande do gráfico temporal (embaixo da tela)."""
    g = s.get('grafico') or grafico_padrao()
    if g.get('visivel', True):
        w = _widget_da_id(s, 'grafico')
        filhos = [html.Div(WIDGETS['grafico']['rotulo'], className='wg-titulo'),
                  html.Div(corpo_widget(w, s, tema), className='wg-corpo')]
        if vazio != 'oculto':
            filhos.append(html.Button(html.I(className='fa-solid fa-ellipsis'), type='button', className='wg-menu',
                                      title='Opções do gráfico', **acao(a='abrir', modo='grafico')))
        return html.Div(className='wg wg-grafico', children=filhos, **{'data-wid': 'grafico', 'data-tipo': 'grafico'})
    if vazio == 'oculto':
        return None
    if vazio == 'min':
        return html.Button([html.I(className='fa-solid fa-plus'), 'Gráfico temporal'], type='button',
                           className='slot-grafico min', **acao(a='gmostrar'))
    return html.Button([html.I(className='fa-solid fa-chart-area'), 'Gráfico temporal — toque para mostrar'],
                       type='button', className='slot-grafico', **acao(a='gmostrar'))


# ---------- galeria de opções com prévia ao vivo ----------
def previa_opcao(tipo, s, tema):
    if tipo in HOST_CLASSES:
        return html.Div(className=HOST_CLASSES[tipo], **{'data-sid': s['id']})
    if tipo == 'metricas':
        return construir_metricas(s['id'])
    if tipo == 'eventos':
        return tabela_eventos_sensor(s['id'])
    fig = figura_widget({'id': 'previa', 'tipo': tipo, 'estilo': None}, s, tema)
    return dcc.Graph(figure=fig, config={'staticPlot': True, 'displayModeBar': False},
                     style={'height': '100%', 'width': '100%'})


def galeria(s, tema, atual=None):
    tiles = []
    for t in PICKER_TIPOS:
        meta = WIDGETS[t]
        tiles.append(html.Div(
            className='opt-tile' + (' atual' if t == atual else ''), role='button', tabIndex=0,
            children=[html.Div([html.I(className=f"fa-solid {meta['icone']} me-2"), meta['rotulo']], className='opt-titulo'),
                      html.Div(previa_opcao(t, s, tema), className='opt-prev'),
                      html.Div(meta['desc'], className='opt-desc')],
            **acao(a='opt', tipo=t)))
    return html.Div(tiles, className='opt-grade')


def seg(opcoes, atual, chave, **extra):
    """Grupo de botões de escolha única (substitui RadioItems; cada botão envia a sua ação)."""
    return html.Div([html.Button(rot, type='button', className='seg-btn' + (' on' if v == atual else ''),
                                 **acao(**{'a': chave, 'v': v}, **extra)) for v, rot in opcoes], className='seg')


def botao_modal(rotulo, icone, a, perigo=False, desabilitado=False, depois=False):
    conteudo = [rotulo, html.I(className=f'fa-solid {icone} ms-2')] if depois else [html.I(className=f'fa-solid {icone} me-2'), rotulo]
    return html.Button(conteudo, type='button', disabled=desabilitado,
                       className='mod-btn' + (' perigo' if perigo else ''), **acao(a=a))


def montar_modal(modo, wid, s, tema, vazio='normal'):
    """Conteúdo do modal: 'add' (galeria), 'card' (ações do cartão + trocar por…) ou 'grafico'."""
    if modo == 'grafico':
        g = s.get('grafico') or grafico_padrao()
        corpo = html.Div([
            html.Div('Estilo do gráfico', className='mod-sec'),
            seg(GRAFICO_ESTILOS, g.get('estilo', 'area'), 'gestilo'),
            html.Div(className='mod-botoes', children=[botao_modal('Ocultar o gráfico', 'fa-eye-slash', 'gocultar')]),
            html.Div('Ele continua com um espaço reservado embaixo, para voltar quando quiser.',
                     className='mod-dica mt-2'),
        ])
        return 'Gráfico temporal', corpo

    layout = s.get('layout') or []
    if modo == 'card':
        i = next((k for k, x in enumerate(layout) if x['id'] == wid), None)
        if i is None:
            return 'Cartão', html.Div('Este cartão não existe mais.')
        w, meta = layout[i], WIDGETS[layout[i]['tipo']]
        acoes = [html.Div('Tamanho', className='mod-sec'), seg(TAMANHOS, w['w'], 'tam')]
        if meta['estilos']:
            acoes += [html.Div('Estilo', className='mod-sec mt-3'),
                      seg(meta['estilos'], w.get('estilo') or meta['estilos'][0][0], 'estilo')]
        acoes.append(html.Div(className='mod-botoes', children=[
            botao_modal('Mover para antes', 'fa-arrow-left', 'esq', desabilitado=i == 0),
            botao_modal('Mover para depois', 'fa-arrow-right', 'dir', desabilitado=i == len(layout) - 1, depois=True),
            botao_modal('Remover', 'fa-trash', 'rem', perigo=True)]))
        corpo = html.Div([*acoes, html.Div('Ou trocar por…', className='mod-sec mt-4'),
                          galeria(s, tema, atual=w['tipo'])])
        return f"Cartão: {meta['rotulo']}", corpo

    corpo = html.Div([
        html.Div('Toque numa opção para colocá-la neste espaço. As prévias usam os dados reais do sensor.',
                 className='mod-dica'),
        galeria(s, tema),
        html.Div(className='mod-rodape', children=[
            html.Div([html.Span('Espaço de adição:', className='me-2 small text-secondary'),
                      seg([('normal', 'Normal'), ('min', 'Minimizado'), ('oculto', 'Oculto')], vazio or 'normal', 'vazio')],
                     className='d-flex align-items-center flex-wrap'),
            html.Button('Restaurar layout padrão', type='button', className='mod-link', **acao(a='restaurar'))]),
    ])
    return 'Adicionar a este espaço', corpo


def serve_layout():
    logo = _logo_arquivo()
    logo_comp = html.Img(src=logo, className='logo-img') if logo else html.Div(className='logo-laser')
    return html.Div(
        className='raiz',
        style={'backgroundColor': 'var(--fundo)', 'color': 'var(--texto)', 'minHeight': '100vh', 'position': 'relative'},
        children=[
            dcc.Store(id='nav', data={'tela': 'home', 'sensor': None}),
            dcc.Store(id='tema', storage_type='local', data='dark'),
            dcc.Store(id='tema-aplicado'),
            dcc.Store(id='config-versao', data=0),
            dcc.Store(id='layout-versao', data=0),
            dcc.Store(id='picker', data=None),
            dcc.Store(id='vazio', storage_type='local', data='normal'),
            dcc.Input(id='acao-in', type='text', value='', style={'display': 'none'}),   # recebe as ações dos toques
            dcc.Interval(id='intervalo-graficos', interval=max(1000, CONFIG['intervalo_ms'])),
            dcc.Download(id='download'),

            # ---- barra superior (só na tela inicial) ----
            html.Div(id='topbar', className='topbar', children=[
                html.Div(id='logo-wrap', children=[logo_comp]),
                html.Div(id='badge-fonte', className='badge-fonte sim', children='Simulação'),
                html.Div(className='botoes', children=[
                    html.Button(html.I(className='fa-solid fa-circle-half-stroke'), id='btn-tema',
                                className='btn-icone', title='Modo noturno / diurno', n_clicks=0),
                    html.Button(html.I(className='fa-solid fa-file-lines'), id='btn-relatorio',
                                className='btn-icone', title='Relatório e exportação', n_clicks=0),
                    html.Button(html.I(className='fa-solid fa-gear'), id='btn-config',
                                className='btn-icone', title='Configurações', n_clicks=0),
                ]),
            ]),

            # ---- tela inicial ----
            html.Div(id='tela-inicial', className='tela-home', style={'display': 'flex'}, children=[
                html.Div(id='row-esferas', className='home-grade'),
            ]),

            # ---- tela de detalhes: cartões + espaço fixo do gráfico ----
            html.Div(id='tela-detalhes', style={'display': 'none'}, children=[
                html.Div(className='detalhe-topo', children=[
                    html.Button(html.I(className='fa-solid fa-arrow-left'), id='btn-voltar',
                                className='btn-icone', title='Voltar', n_clicks=0),
                    html.H2(id='titulo-detalhes'),
                    html.Button(html.I(className='fa-solid fa-eye-slash'), id='btn-olho', type='button',
                                className='btn-icone', title='Ocultar espaços e menus (modo apresentação)',
                                **{'data-acao': '{"a":"olho"}'}),
                ]),
                html.Div(id='grade-detalhe', className='grade'),
                html.Div(id='grafico-slot', className='grafico-slot'),
            ]),

            # ---- janela de opções (galeria de prévias / menu do cartão) ----
            dbc.Modal(id='modal-opcoes', is_open=False, size='xl', scrollable=True, centered=True, children=[
                dbc.ModalHeader(dbc.ModalTitle(id='modal-titulo')),
                dbc.ModalBody(id='modal-corpo'),
            ]),

            # ---- tela de configurações ----
            html.Div(id='tela-config', style={'display': 'none'}, children=[
                html.Div(style={'maxWidth': '1100px', 'margin': '0 auto'}, children=[
                    html.Div(style={'display': 'flex', 'alignItems': 'center', 'gap': '16px', 'marginBottom': '24px'}, children=[
                        html.Button(html.I(className='fa-solid fa-arrow-left'), id='btn-config-voltar',
                                    className='btn-icone', title='Voltar', n_clicks=0),
                        html.H2('Configurações', style={'margin': 0, 'fontWeight': 'bold'}),
                    ]),

                    dbc.Card(dbc.CardBody([
                        html.H5('Geral', className='mb-3'),
                        dbc.Row([
                            dbc.Col(dbc.Button([html.I(className='fa-solid fa-circle-half-stroke me-2'),
                                                'Alternar modo noturno / diurno'],
                                               id='btn-tema-cfg', color='secondary', outline=True, n_clicks=0),
                                    md=4, className='mb-3'),
                            dbc.Col(dbc.Switch(id='cfg-logo', label='Mostrar logo na tela inicial',
                                               value=CONFIG['mostrar_logo']), md=4, className='mb-3'),
                            dbc.Col(dbc.Switch(id='cfg-nomes', label='Mostrar nome sob cada representação',
                                               value=CONFIG['mostrar_nomes']), md=4, className='mb-3'),
                        ], align='center'),
                        dbc.Row([
                            campo('Tamanho máximo na tela inicial (px)',
                                  dbc.Input(id='cfg-tamanho', type='number', min=160, max=600, step=10,
                                            value=CONFIG['tamanho_esfera']), md=3),
                            campo('Taxa de atualização (ms)',
                                  dbc.Input(id='cfg-intervalo', type='number', min=50, max=5000, step=50,
                                            value=CONFIG['intervalo_ms']), md=3),
                            campo('Gravar no histórico a cada (s)',
                                  dbc.Input(id='cfg-gravacao', type='number', min=0.25, max=3600, step='any',
                                            value=CONFIG['gravacao_s']), md=3),
                            campo('Reter histórico por (dias, 0 = sempre)',
                                  dbc.Input(id='cfg-retencao', type='number', min=0, max=3650, step=1,
                                            value=CONFIG['retencao_dias']), md=3),
                        ]),
                    ]), className='mb-4', style=card_estilo()),

                    dbc.Card(dbc.CardBody([
                        html.H5('Fonte dos dados', className='mb-3'),
                        dbc.Row([
                            campo('Fonte', dbc.Select(id='cfg-fonte', value=CONFIG['fonte'],
                                                      options=[{'label': r, 'value': v} for v, r in FONTES]), md=3),
                            campo('Porta serial', dbc.Select(id='cfg-porta', options=opcoes_portas(),
                                                             value=CONFIG['serial_porta']), md=4),
                            campo('Velocidade (baud)', dbc.Select(id='cfg-baud', value=str(CONFIG['serial_baud']),
                                                                  options=[{'label': str(b), 'value': str(b)} for b in BAUDS]),
                                  md=3),
                            dbc.Col(dbc.Button([html.I(className='fa-solid fa-rotate me-2'), 'Atualizar portas'],
                                               id='btn-portas', color='secondary', outline=True, size='sm', n_clicks=0),
                                    md=2, className='mb-2 d-flex align-items-end'),
                        ]),
                        html.Div(id='serial-status', className='mb-2'),
                        dbc.Accordion([dbc.AccordionItem(html.Pre(id='serial-monitor', className='meta-pre'),
                                                         title='Monitor serial (últimas linhas recebidas)')],
                                      start_collapsed=True),
                        html.Div('Cada linha enviada pelo Arduino deve trazer as leituras, em um destes formatos: '
                                 '{"temp":23.5,"turb":45.2}  |  temp=23.5,turb=45.2  |  23.5,45.2,320 '
                                 '(posicional, na ordem dos sensores abaixo). A chave é o "canal serial" de cada sensor.',
                                 className='small text-secondary mt-2'),
                    ]), className='mb-4', style=card_estilo()),

                    html.H5('Sensores e faixas de operação', className='mb-3'),
                    html.Div(id='lista-config'),
                    dbc.Row([
                        dbc.Col(dbc.InputGroup([
                            dbc.Select(id='cfg-novo-tipo', options=opcoes_tipos(), value='generico'),
                            dbc.Button([html.I(className='fa-solid fa-plus me-2'), 'Adicionar sensor'],
                                       id='btn-add', color='primary', outline=True, n_clicks=0),
                        ]), md=6, className='mb-3'),
                    ]),
                    html.Div(style={'display': 'flex', 'gap': '16px', 'alignItems': 'center', 'marginTop': '8px'}, children=[
                        dbc.Button([html.I(className='fa-solid fa-floppy-disk me-2'), 'Salvar'],
                                   id='btn-salvar', color='primary', n_clicks=0),
                        html.Div(id='msg-config', style={'flex': '1'}),
                    ]),
                ])
            ]),

            # ---- tela de relatório ----
            html.Div(id='tela-relatorio', style={'display': 'none'}, children=[
                html.Div(style={'maxWidth': '1200px', 'margin': '0 auto'}, children=[
                    html.Div(style={'display': 'flex', 'alignItems': 'center', 'gap': '16px', 'marginBottom': '24px'}, children=[
                        html.Button(html.I(className='fa-solid fa-arrow-left'), id='btn-rel-voltar',
                                    className='btn-icone', title='Voltar', n_clicks=0),
                        html.H2('Relatório e exportação', style={'margin': 0, 'fontWeight': 'bold'}),
                    ]),
                    dbc.Card(dbc.CardBody([
                        dbc.Row([
                            dbc.Col([dbc.Label('Sensores', className='small text-secondary mb-1'),
                                     dbc.Checklist(id='rel-sensores', options=[], value=[], inline=True)],
                                    xs=12, md=12, className='mb-3'),
                        ]),
                        dbc.Row([
                            campo('Período', dbc.Select(id='rel-periodo', value='1h', options=[
                                {'label': 'Últimos 15 min', 'value': '15m'}, {'label': 'Última hora', 'value': '1h'},
                                {'label': 'Últimas 6 horas', 'value': '6h'}, {'label': 'Últimas 24 horas', 'value': '24h'},
                                {'label': 'Últimos 7 dias', 'value': '7d'}, {'label': 'Tudo', 'value': 'tudo'},
                                {'label': 'Personalizado…', 'value': 'custom'}]), md=3),
                            campo('Início (personalizado)', dbc.Input(id='rel-ini', type='datetime-local'), md=3),
                            campo('Fim (personalizado)', dbc.Input(id='rel-fim', type='datetime-local'), md=3),
                            campo('Resolução', dbc.Select(id='rel-resolucao', value='auto', options=[
                                {'label': 'Automática', 'value': 'auto'}, {'label': 'Bruto (como gravado)', 'value': 'bruto'},
                                {'label': 'Média por 1 min', 'value': '1min'}, {'label': 'Média por 5 min', 'value': '5min'},
                                {'label': 'Média por 15 min', 'value': '15min'}, {'label': 'Média por 1 h', 'value': '1h'}]),
                                  md=3),
                        ]),
                        dbc.Button([html.I(className='fa-solid fa-rotate me-2'), 'Atualizar'],
                                   id='btn-rel-atualizar', color='secondary', outline=True, n_clicks=0),
                    ]), className='mb-4', style=card_estilo()),

                    html.Div(id='rel-msg', className='mb-3'),
                    html.H5('Resumo do período', className='mb-2'),
                    html.Div(id='rel-resumo', className='mb-4'),
                    dcc.Graph(id='rel-grafico', config={'displayModeBar': False}, className='mb-4'),
                    html.H5('Registro de eventos (log)', className='mb-2'),
                    html.Div(id='rel-eventos', className='mb-4'),

                    html.H5('Exportar', className='mb-2'),
                    html.Div('Usa o período, os sensores e a resolução escolhidos acima.',
                             className='small text-secondary mb-2'),
                    html.Div(style={'display': 'flex', 'gap': '12px', 'flexWrap': 'wrap'}, children=[
                        dbc.Button([html.I(className='fa-solid fa-file-csv me-2'), 'CSV (leituras)'],
                                   id='btn-exp-csv', color='primary', outline=True, n_clicks=0),
                        dbc.Button([html.I(className='fa-solid fa-file-code me-2'), 'JSON (completo)'],
                                   id='btn-exp-json', color='primary', outline=True, n_clicks=0),
                        dbc.Button([html.I(className='fa-solid fa-file-zipper me-2'), 'ZIP (dados + log + configurações + metadados)'],
                                   id='btn-exp-zip', color='primary', n_clicks=0),
                    ]),
                    dbc.Accordion([dbc.AccordionItem(html.Pre(id='rel-meta', className='meta-pre'),
                                                     title='Metadados do relatório')],
                                  start_collapsed=True, className='mt-4'),
                    html.Div(style={'marginTop': '32px'}, children=[
                        dbc.Button([html.I(className='fa-solid fa-trash me-2'), 'Apagar histórico (leituras e eventos)'],
                                   id='btn-limpar', color='danger', outline=True, size='sm', n_clicks=0),
                        dcc.ConfirmDialog(id='confirm-limpar',
                                          message='Apagar TODAS as leituras e eventos gravados? Isso não pode ser desfeito '
                                                  '(o histórico de configurações é mantido).'),
                    ]),
                ])
            ]),
        ])


app = dash.Dash(
    __name__,
    external_stylesheets=[dbc.themes.BOOTSTRAP, dbc.icons.FONT_AWESOME],
    meta_tags=[{'name': 'viewport', 'content': 'width=device-width, initial-scale=1'}],
    suppress_callback_exceptions=True,
    title='Monitoramento de Sensores',
)
app.index_string = (INDEX_TEMPLATE.replace('/*CSS*/', CSS + CSS_EXTRA).replace('/*JS*/', JS_GAUGE + JS_EXTRA)
                    .replace('__CORES__', json.dumps({k: v['cor_destaque'] for k, v in TIPOS.items()})))
app.layout = serve_layout          # função: relê a configuração a cada carregamento da página
server = app.server                # objeto Flask (para gunicorn: gunicorn arquivo:server)


@server.route('/api/estado')
def api_estado():
    resp = jsonify(estado_atual())
    resp.headers['Cache-Control'] = 'no-store'
    return resp


# ============================================================
# 10. CALLBACKS
# ============================================================
# ---------- tema (noturno/diurno), guardado em cada dispositivo ----------
@app.callback(
    Output('tema', 'data'),
    Input('btn-tema', 'n_clicks'), Input('btn-tema-cfg', 'n_clicks'),
    State('tema', 'data'),
    prevent_initial_call=True)
def alternar_tema(_a, _b, tema):
    return 'dark' if tema == 'light' else 'light'


app.clientside_callback(
    "function(t){ document.documentElement.setAttribute('data-bs-theme', t || 'dark'); return t; }",
    Output('tema-aplicado', 'data'), Input('tema', 'data'))


# ---------- navegação: feita no NAVEGADOR (resposta instantânea, sem viagem ao servidor) ----------
app.clientside_callback(
    """function (esf, v, c, cv, r, rv) {
        var ctx = window.dash_clientside.callback_context, NU = window.dash_clientside.no_update;
        var t = ctx.triggered_id;
        var val = (ctx.triggered && ctx.triggered.length) ? ctx.triggered[0].value : null;
        if (!t || !val) { return NU; }
        if (typeof t === 'object') { return { tela: 'detalhe', sensor: t.id }; }
        if (t === 'btn-config') { return { tela: 'config', sensor: null }; }
        if (t === 'btn-relatorio') { return { tela: 'relatorio', sensor: null }; }
        return { tela: 'home', sensor: null };
    }""",
    Output('nav', 'data'),
    Input({'type': 'esfera', 'id': ALL}, 'n_clicks'),
    Input('btn-voltar', 'n_clicks'), Input('btn-config', 'n_clicks'), Input('btn-config-voltar', 'n_clicks'),
    Input('btn-relatorio', 'n_clicks'), Input('btn-rel-voltar', 'n_clicks'),
    prevent_initial_call=True)

app.clientside_callback(
    """function (nav) {
        var NU = window.dash_clientside.no_update, oc = { display: 'none' };
        nav = nav || {};
        if (nav.tela === 'detalhe' && nav.sensor) {
            var est = window.SensorDash ? window.SensorDash.estado().sensores[nav.sensor] : null;
            var cor = (window.__CORES || {})[est ? est.tipo : ''] || 'inherit';
            return [oc, { display: 'block' }, oc, oc, oc,
                    'Monitoramento: ' + (est ? est.nome : nav.sensor), { color: cor }];
        }
        if (nav.tela === 'config') { return [oc, oc, { display: 'block' }, oc, oc, NU, NU]; }
        if (nav.tela === 'relatorio') { return [oc, oc, oc, { display: 'block' }, oc, NU, NU]; }
        return [{ display: 'flex' }, oc, oc, oc, {}, NU, NU];
    }""",
    Output('tela-inicial', 'style'), Output('tela-detalhes', 'style'), Output('tela-config', 'style'),
    Output('tela-relatorio', 'style'), Output('topbar', 'style'),
    Output('titulo-detalhes', 'children'), Output('titulo-detalhes', 'style'),
    Input('nav', 'data'))

# o relógio dos gráficos só roda onde é preciso (detalhe e configurações): nada de pedidos à toa na tela inicial
app.clientside_callback(
    "function (n) { return !(n && (n.tela === 'detalhe' || n.tela === 'config')); }",
    Output('intervalo-graficos', 'disabled'), Input('nav', 'data'))

# a janela de opções abre NA HORA (no navegador); o servidor preenche as prévias logo em seguida
app.clientside_callback(
    """function (txt) {
        var NU = window.dash_clientside.no_update;
        if (!txt) { return [NU, NU, NU]; }
        var a;
        try { a = JSON.parse(txt); } catch (e) { return [NU, NU, NU]; }
        if (a.a !== 'abrir') { return [NU, NU, NU]; }
        return [true, 'Carregando…', 'Carregando opções…'];
    }""",
    Output('modal-opcoes', 'is_open'), Output('modal-titulo', 'children'), Output('modal-corpo', 'children'),
    Input('acao-in', 'value'), prevent_initial_call=True)


# ---------- tela inicial: um cartão por sensor visível, que se reorganiza conforme a largura ----------
@app.callback(
    Output('row-esferas', 'children'), Output('row-esferas', 'style'),
    Output('logo-wrap', 'style'), Output('intervalo-graficos', 'interval'),
    Input('config-versao', 'data'))
def construir_home(_v):
    with LOCK:
        sensores = [dict(s) for s in CONFIG['sensores'] if s['visivel']]
        tam = CONFIG['tamanho_esfera']
        nomes = CONFIG['mostrar_nomes']
        logo = CONFIG['mostrar_logo']
        intervalo = max(1000, CONFIG['intervalo_ms'])
    n = len(sensores)
    if not sensores:
        filhos = [html.Div('Nenhum sensor visível. Abra as configurações (engrenagem) para ativar ou adicionar sensores.',
                           className='vazio')]
        estilo = {}
    else:
        classe = HOST_CLASSES
        filhos = []
        for s in sensores:
            tipo = s.get('home_tipo', 'esfera')
            conteudo = [html.Div(className=classe[tipo], **{'data-sid': s['id']})]
            if nomes:
                conteudo.append(html.Div(s['nome'], className='legenda-esfera'))
            filhos.append(html.Div(id={'type': 'esfera', 'id': s['id']}, n_clicks=0, children=conteudo,
                                   className=f'home-tile home-{tipo}', style={'maxWidth': f'{tam}px'}))
        estilo = {'maxWidth': f'{n * tam + (n - 1) * 48}px'}      # agrupa os cartões no centro em telas largas
    return filhos, estilo, ({} if logo else {'visibility': 'hidden'}), intervalo


# ---------- tela de detalhe: cartões, espaço vazio "+", gráfico fixo ----------
@app.callback(
    Output('grade-detalhe', 'children'), Output('grafico-slot', 'children'),
    Output('btn-olho', 'children'), Output('btn-olho', 'title'),
    Input('nav', 'data'), Input('layout-versao', 'data'), Input('vazio', 'data'),
    State('tema', 'data'),
    prevent_initial_call=True)
def renderizar_detalhe(nav, _v, vazio, tema):
    if not nav or nav.get('tela') != 'detalhe' or not nav.get('sensor'):
        raise PreventUpdate
    s = snapshot(nav['sensor'])
    if s is None:
        raise PreventUpdate
    vazio = vazio or 'normal'
    layout = s.get('layout') or []
    menu = vazio != 'oculto'                           # modo apresentação: sem menus nem espaços vazios
    filhos = [componente_card(w, s, tema, menu) for w in layout]
    if menu and len(layout) < MAX_CARDS:
        filhos.append(slot_add(vazio))
    if vazio == 'oculto':
        icone, titulo = 'fa-solid fa-eye', 'Mostrar de novo os espaços de adição e os menus'
    else:
        icone, titulo = 'fa-solid fa-eye-slash', 'Ocultar espaços e menus (modo apresentação)'
    return filhos, espaco_grafico(s, vazio, tema), html.I(className=icone), titulo


@app.callback(
    Output({'type': 'wg-graf', 'wid': ALL}, 'figure'), Output({'type': 'wg-html', 'wid': ALL}, 'children'),
    Input('intervalo-graficos', 'n_intervals'), State('nav', 'data'), State('tema', 'data'),
    prevent_initial_call=True)
def atualizar_widgets(_n, nav, tema):
    if not nav or nav.get('tela') != 'detalhe' or not nav.get('sensor'):
        raise PreventUpdate
    s = snapshot(nav['sensor'])
    if s is None:
        raise PreventUpdate
    saidas_graf, saidas_html = ctx.outputs_list
    figs, hts = [], []
    for o in saidas_graf:
        w = _widget_da_id(s, o['id']['wid'])
        fig = figura_widget(w, s, tema) if w else None
        figs.append(fig if fig is not None else dash.no_update)
    for o in saidas_html:
        w = _widget_da_id(s, o['id']['wid'])
        cont = conteudo_html(w, s) if w else None
        hts.append(cont if cont is not None else dash.no_update)
    return figs, hts


@app.callback(
    Output('layout-versao', 'data'), Output('vazio', 'data'),
    Output('modal-opcoes', 'is_open', allow_duplicate=True),
    Output('modal-titulo', 'children', allow_duplicate=True), Output('modal-corpo', 'children', allow_duplicate=True),
    Output('picker', 'data'),
    Input('acao-in', 'value'),
    State('nav', 'data'), State('picker', 'data'), State('vazio', 'data'),
    State('layout-versao', 'data'), State('tema', 'data'),
    prevent_initial_call=True)
def acao_detalhe(texto, nav, picker, vazio, versao, tema):
    """Todas as interações da tela de detalhe chegam aqui como uma ação em JSON (ver acao() e o
    JavaScript): abrir a galeria/menu, escolher uma representação, tamanho, estilo, mover, remover,
    espaço de adição (normal/minimizado/oculto) e modo apresentação (olho)."""
    NU = dash.no_update
    try:
        ac = json.loads(texto or '')
    except ValueError:
        raise PreventUpdate
    if not isinstance(ac, dict) or not nav or nav.get('tela') != 'detalhe' or not nav.get('sensor'):
        raise PreventUpdate
    a, sid = ac.get('a'), nav['sensor']
    vazio, picker = vazio or 'normal', picker or {}

    # ---- espaço de adição e modo apresentação (só preferência deste dispositivo) ----
    if a == 'olho':
        return NU, ('normal' if vazio == 'oculto' else 'oculto'), NU, NU, NU, NU
    if a == 'vazio':
        v = ac.get('v')
        if v not in ('normal', 'min', 'oculto') or v == vazio:
            raise PreventUpdate
        return NU, v, NU, NU, NU, NU

    # ---- abrir a galeria / o menu do cartão / o menu do gráfico ----
    if a == 'abrir':
        modo = ac.get('modo')
        s = snapshot(sid)
        if modo not in ('add', 'card', 'grafico') or s is None:
            raise PreventUpdate
        wid = 'grafico' if modo == 'grafico' else ac.get('wid')
        titulo, corpo = montar_modal(modo, wid, s, tema, vazio)
        return NU, NU, True, titulo, corpo, {'modo': modo, 'wid': wid}

    # ---- escolhas que mudam o layout: aplicam, salvam e fecham a janela ----
    wid, v = picker.get('wid'), ac.get('v')
    with LOCK:
        s = _buscar(sid)
        if s is None:
            raise PreventUpdate
        layout, graf = s.get('layout', []), s.get('grafico') or grafico_padrao()
        novo_layout, novo_graf = layout, graf
        if a == 'opt':
            if picker.get('modo') == 'card' and wid:
                novo_layout = operar_layout(layout, 'trocar', wid=wid, tipo=ac.get('tipo'))
            else:
                novo_layout = operar_layout(layout, 'adicionar', tipo=ac.get('tipo'))
        elif a == 'tam':
            novo_layout = operar_layout(layout, 'tamanho', wid=wid, w=v)
        elif a == 'estilo':
            novo_layout = operar_layout(layout, 'estilo', wid=wid, estilo=v)
        elif a in ('esq', 'dir'):
            novo_layout = operar_layout(layout, a, wid=wid)
        elif a == 'rem':
            novo_layout = operar_layout(layout, 'remover', wid=wid)
        elif a == 'restaurar':
            novo_layout, novo_graf = layout_padrao(), grafico_padrao()
        elif a == 'gestilo':
            novo_graf = operar_grafico(graf, 'estilo', estilo=v)
        elif a == 'gocultar':
            novo_graf = operar_grafico(graf, 'ocultar')
        elif a == 'gmostrar':
            novo_graf = operar_grafico(graf, 'mostrar')
        else:
            raise PreventUpdate
        if novo_layout == layout and novo_graf == graf:       # nada mudou
            raise PreventUpdate
        s['layout'], s['grafico'] = novo_layout, novo_graf
        nome = s['nome']
    salvar_config()
    if a == 'restaurar':
        log_evento('config', f'{nome}: layout da tela de detalhe restaurado ao padrão', sid)
    return (versao or 0) + 1, NU, False, NU, NU, NU


# ---------- tela de configurações ----------
@app.callback(Output('lista-config', 'children'), Input('config-versao', 'data'))
def construir_lista_config(_v):
    with LOCK:
        sensores = [dict(s) for s in CONFIG['sensores']]
    if not sensores:
        return html.Div('Nenhum sensor configurado.', style={'color': 'var(--texto-suave)'}, className='mb-3')
    return [linha_config(s, i, len(sensores)) for i, s in enumerate(sensores)]


@app.callback(Output('cfg-porta', 'options'), Input('btn-portas', 'n_clicks'), Input('nav', 'data'),
              prevent_initial_call=True)
def atualizar_portas(_n, nav):
    if not nav or nav.get('tela') != 'config':
        raise PreventUpdate
    return opcoes_portas()


@app.callback(Output('serial-status', 'children'), Output('serial-monitor', 'children'),
              Input('intervalo-graficos', 'n_intervals'), Input('nav', 'data'), prevent_initial_call=True)
def atualizar_serial(_n, nav):
    if not nav or nav.get('tela') != 'config':
        raise PreventUpdate
    with LOCK:
        est, fonte = dict(SERIAL_ESTADO), CONFIG['fonte']
        log = list(SERIAL_LOG)[-15:]
    if fonte != 'arduino':
        status = html.Div([html.Span('● ', style={'color': STATUS_COR['atencao']}),
                           'Fonte atual: simulação. Escolha "Arduino" e salve para ler a porta serial.'])
    elif serial is None:
        status = html.Div([html.Span('● ', style={'color': STATUS_COR['problema']}),
                           'pyserial não está instalado: rode  pip install pyserial'])
    elif est['conectado']:
        status = html.Div([html.Span('● ', style={'color': STATUS_COR['normal']}),
                           f"Conectado a {est['porta']} — {est['linhas_ok']} linhas válidas, "
                           f"{est['linhas_ruins']} inválidas"])
    else:
        status = html.Div([html.Span('● ', style={'color': STATUS_COR['problema']}),
                           f"Desconectado — {est['erro'] or 'aguardando a porta'}"])
    monitor = '\n'.join(f"{datetime.fromtimestamp(t).strftime('%H:%M:%S')}  {'OK ' if ok else 'ERR'}  {linha}"
                        for t, linha, ok in log) or 'Nenhuma linha recebida ainda.'
    return status, monitor


CAMPOS_NUM = {'emin': 'escala_min', 'emax': 'escala_max', 'opmin': 'op_min', 'opmax': 'op_max',
              'margem': 'margem_pct'}


def _ler_edicoes():
    """Valores digitados nos campos de cada sensor: {id: {familia: valor}}."""
    edits = {}
    for grupo in ctx.states_list:
        if isinstance(grupo, list):
            for item in grupo:
                idd = item['id']
                edits.setdefault(idd['id'], {})[idd['type'][4:]] = item.get('value')
    return edits


def _aplicar_edicao(s, e, estrito):
    """Devolve (sensor_atualizado, erros)."""
    novo, erros = dict(s), []
    if 'nome' in e and e['nome'] is not None:
        novo['nome'] = str(e['nome']).strip()
    if 'un' in e and e['un'] is not None:
        novo['unidade'] = str(e['un']).strip()
    if 'canal' in e and e['canal'] is not None:
        novo['canal'] = str(e['canal']).strip() or s['id']
    if e.get('tipo') in TIPOS:
        novo['tipo'] = e['tipo']
    if e.get('home') in HOME_TIPOS:
        novo['home_tipo'] = e['home']
    if 'vis' in e:
        novo['visivel'] = bool(e['vis'])
    for fam, chave in CAMPOS_NUM.items():
        if fam in e:
            x = _num(e[fam])
            if x is None:
                if estrito:
                    erros.append('há um campo numérico vazio ou inválido')
            else:
                novo[chave] = x
    if not erros:
        erros = validar_sensor(novo)
    return novo, erros


@app.callback(
    Output('config-versao', 'data'), Output('msg-config', 'children'),
    Input('btn-salvar', 'n_clicks'), Input('btn-add', 'n_clicks'),
    Input({'type': 'btn-up', 'id': ALL}, 'n_clicks'),
    Input({'type': 'btn-down', 'id': ALL}, 'n_clicks'),
    Input({'type': 'btn-rem', 'id': ALL}, 'n_clicks'),
    State('cfg-logo', 'value'), State('cfg-nomes', 'value'),
    State('cfg-tamanho', 'value'), State('cfg-intervalo', 'value'),
    State('cfg-gravacao', 'value'), State('cfg-retencao', 'value'),
    State('cfg-fonte', 'value'), State('cfg-porta', 'value'), State('cfg-baud', 'value'),
    State('cfg-novo-tipo', 'value'), State('config-versao', 'data'),
    State({'type': 'cfg-vis', 'id': ALL}, 'value'),
    State({'type': 'cfg-nome', 'id': ALL}, 'value'),
    State({'type': 'cfg-tipo', 'id': ALL}, 'value'),
    State({'type': 'cfg-un', 'id': ALL}, 'value'),
    State({'type': 'cfg-canal', 'id': ALL}, 'value'),
    State({'type': 'cfg-home', 'id': ALL}, 'value'),
    State({'type': 'cfg-emin', 'id': ALL}, 'value'),
    State({'type': 'cfg-emax', 'id': ALL}, 'value'),
    State({'type': 'cfg-opmin', 'id': ALL}, 'value'),
    State({'type': 'cfg-opmax', 'id': ALL}, 'value'),
    State({'type': 'cfg-margem', 'id': ALL}, 'value'),
    prevent_initial_call=True)
def acoes_config(_s, _a, _u, _d, _r, logo, nomes, tam, intervalo, grav, ret, fonte, porta, baud,
                 novo_tipo, versao, *_campos):
    trig = ctx.triggered_id
    if trig is None or not ctx.triggered[0]['value']:
        raise PreventUpdate
    estrito = (trig == 'btn-salvar')
    edits = _ler_edicoes()

    with LOCK:
        antes = copy.deepcopy(CONFIG)
        sensores, erros = [], []
        for s in CONFIG['sensores']:
            novo, errs = _aplicar_edicao(s, edits.get(s['id'], {}), estrito)
            if errs:
                erros.extend(f"{s['nome']}: {m}" for m in errs)
                novo = s                      # edição inválida não é aplicada
            sensores.append(novo)

        valores = {'tamanho_esfera': _num(tam), 'intervalo_ms': _num(intervalo),
                   'gravacao_s': _num(grav), 'retencao_dias': _num(ret)}
        if estrito:
            for k, rot, lo, hi in GLOBAIS:
                x = valores[k]
                if x is None or not lo <= x <= hi:
                    erros.append(f'{rot}: use um valor entre {lo:g} e {hi:g}')
            canais = [str(s.get('canal') or s['id']).lower() for s in sensores]
            if len(set(canais)) != len(canais):
                erros.append('Canal serial: cada sensor precisa de um canal diferente')
            if erros:
                return dash.no_update, dbc.Alert([html.Div(e) for e in erros], color='danger',
                                                 className='mb-0 py-2')

        CONFIG['sensores'] = sensores
        CONFIG['mostrar_logo'] = bool(logo)
        CONFIG['mostrar_nomes'] = bool(nomes)
        for k, _rot, lo, hi in GLOBAIS:
            x = valores[k]
            if x is not None and lo <= x <= hi:
                CONFIG[k] = x if k == 'gravacao_s' else int(x)
        if fonte in dict(FONTES):
            CONFIG['fonte'] = fonte
        if isinstance(porta, str) and porta.strip():
            CONFIG['serial_porta'] = porta.strip()
        b = _num(baud)
        if b is not None and int(b) in BAUDS:
            CONFIG['serial_baud'] = int(b)

        msg = dash.no_update
        motivo = 'salvar'
        if estrito:
            msg = dbc.Alert('Configurações salvas.', color='success', duration=3000, className='mb-0 py-2')
        elif trig == 'btn-add':
            motivo = 'adicionar sensor'
            ids = {s['id'] for s in CONFIG['sensores']}
            tipo = novo_tipo if novo_tipo in TIPOS else 'generico'
            rotulo = TIPOS[tipo]['rotulo']
            n = sum(1 for s in CONFIG['sensores'] if s['tipo'] == tipo)
            CONFIG['sensores'].append(novo_sensor(tipo, usados=ids, nome=rotulo if n == 0 else f'{rotulo} {n + 1}'))
        elif isinstance(trig, dict):
            lista = CONFIG['sensores']
            pos = next((k for k, s in enumerate(lista) if s['id'] == trig['id']), None)
            if pos is not None:
                if trig['type'] == 'btn-up' and pos > 0:
                    motivo = 'reordenar'
                    lista[pos - 1], lista[pos] = lista[pos], lista[pos - 1]
                elif trig['type'] == 'btn-down' and pos < len(lista) - 1:
                    motivo = 'reordenar'
                    lista[pos + 1], lista[pos] = lista[pos], lista[pos + 1]
                elif trig['type'] == 'btn-rem':
                    motivo = 'remover sensor'
                    lista.pop(pos)
        garantir_runtime()
        mudancas = diferencas_config(antes, CONFIG)
    salvar_config()
    if mudancas:                              # log de eventos + cópia da configuração no histórico
        for sid, texto in mudancas[:30]:
            log_evento('config', texto, sid)
        registrar_config_historico(motivo)
    return (versao or 0) + 1, msg


# ---------- relatório ----------
@app.callback(
    Output('rel-sensores', 'options'), Output('rel-sensores', 'value'),
    Input('config-versao', 'data'), State('rel-sensores', 'value'))
def preencher_filtros(_v, atual):
    with LOCK:
        sensores = [dict(s) for s in CONFIG['sensores']]
    opcoes = [{'label': s['nome'], 'value': s['id']} for s in sensores]
    ids = [s['id'] for s in sensores]
    escolhidos = [i for i in (atual or []) if i in ids]
    return opcoes, (escolhidos or ids)


def _parametros_relatorio(sensores, periodo, ini, fim):
    with LOCK:
        validos = [s['id'] for s in CONFIG['sensores']]
    ids = [i for i in (sensores or []) if i in validos]
    t0, t1 = janela(periodo or '1h', ini, fim)
    return ids, t0, t1


@app.callback(
    Output('rel-resumo', 'children'), Output('rel-grafico', 'figure'), Output('rel-eventos', 'children'),
    Output('rel-meta', 'children'), Output('rel-msg', 'children'),
    Input('nav', 'data'), Input('btn-rel-atualizar', 'n_clicks'),
    Input('rel-sensores', 'value'), Input('rel-periodo', 'value'),
    Input('rel-ini', 'value'), Input('rel-fim', 'value'), Input('rel-resolucao', 'value'),
    State('tema', 'data'),
    prevent_initial_call=True)
def atualizar_relatorio(nav, _n, sensores, periodo, ini, fim, resolucao, tema):
    if not nav or nav.get('tela') != 'relatorio':
        raise PreventUpdate
    ids, t0, t1 = _parametros_relatorio(sensores, periodo, ini, fim)
    rel = montar_relatorio(ids, t0, t1, resolucao or 'auto')
    aviso = None
    fontes = rel['meta']['fontes_no_periodo']
    if 'simulacao' in fontes:
        aviso = dbc.Alert([html.I(className='fa-solid fa-triangle-exclamation me-2'),
                           'Este período contém dados SIMULADOS (a fonte "simulacao" fica registrada em cada leitura).'],
                          color='warning', className='py-2 mb-0')
    return (tabela_resumo(ids, rel['resumo']),
            fig_relatorio(ids, rel, cores_grafico(tema)),
            tabela_eventos(rel['eventos']),
            json.dumps(rel['meta'], ensure_ascii=False, indent=2),
            aviso)


@app.callback(
    Output('download', 'data'),
    Input('btn-exp-csv', 'n_clicks'), Input('btn-exp-json', 'n_clicks'), Input('btn-exp-zip', 'n_clicks'),
    State('rel-sensores', 'value'), State('rel-periodo', 'value'), State('rel-ini', 'value'),
    State('rel-fim', 'value'), State('rel-resolucao', 'value'),
    prevent_initial_call=True)
def exportar_dados(_c, _j, _z, sensores, periodo, ini, fim, resolucao):
    if ctx.triggered_id is None or not ctx.triggered[0]['value']:
        raise PreventUpdate
    formato = {'btn-exp-csv': 'csv', 'btn-exp-json': 'json', 'btn-exp-zip': 'zip'}[ctx.triggered_id]
    ids, t0, t1 = _parametros_relatorio(sensores, periodo, ini, fim)
    bucket = RESOLUCOES.get(resolucao or 'auto')
    if bucket is None:
        bucket = 0                           # automática na exportação = bruto (nada se perde)
    dados, nome, tipo = exportar(formato, ids, t0, t1, bucket)
    log_evento('exportação', f'{nome} ({formato.upper()}, {len(dados) / 1024:.0f} KB, período {fmt_ts(t0)} a {fmt_ts(t1)})')
    return dcc.send_bytes(dados, nome, type=tipo)


@app.callback(Output('confirm-limpar', 'displayed'), Input('btn-limpar', 'n_clicks'), prevent_initial_call=True)
def pedir_confirmacao(n):
    if not n:
        raise PreventUpdate
    return True


@app.callback(Output('rel-msg', 'children', allow_duplicate=True),
              Input('confirm-limpar', 'submit_n_clicks'), prevent_initial_call=True)
def confirmar_limpeza(n):
    if not n:
        raise PreventUpdate
    n1, n2 = limpar_historico()
    return dbc.Alert(f'Histórico apagado: {n1} leituras e {n2} eventos.', color='success',
                     duration=4000, className='py-2 mb-0')


# ============================================================
# 11. MAIN
# ============================================================
if __name__ == '__main__':
    iniciar_aquisicao()
    # host 0.0.0.0 = acessível por outros dispositivos da rede (tablet)
    # debug=False: o reloader do debug duplicaria as threads de aquisição/gravação
    app.run(host='0.0.0.0', port=8050, debug=False)