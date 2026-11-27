# Dashboard de Sensores — Temperatura, Turbidez e Condutividade

Dashboard web para monitorar sensores de um **Arduino** em tempo real, feito em
**Python (Dash/Flask)** e acessível por **computador, tablet e celular** pela
rede local. O diferencial do projeto é o **design: toda a identidade visual foi
pensada e desenhada do zero**, da esfera de cada sensor ao editor de layout.

<p align="center">
  <img src="docs/screenshots/01-desktop-escuro-home.jpg" alt="Tela inicial no computador, tema escuro, com as esferas de temperatura, turbidez e condutividade" width="900">
</p>

> As capturas deste README usam o modo **Simulação** (dados fictícios), indicado
> pelo selo amarelo no topo da tela.

---

## Design e identidade visual

Em vez de usar gráficos prontos, cada sensor é representado por uma **esfera**:
um velocímetro circular desenhado em SVG no navegador, com ícone próprio,
zonas de operação, ponteiro e valor curvado acompanhando o arco.

- **Uma esfera por sensor, com ícone próprio:** termômetro, gota e raio, que
  enchem e reagem ao valor medido.
- **Cor com significado:** verde estático = dentro da faixa; amarelo piscando
  = perto de um limite (pisca mais rápido quanto mais perto); vermelho piscando
  = fora da faixa. O estado se lê de longe, sem precisar ler o número.
- **Tema escuro e claro**, trocados por um botão, com a mesma paleta
  adaptada nos dois modos.
- **Logo em "gravação a laser":** o placeholder do canto da tela é um círculo
  em tons de cinza do fundo; basta colocar `assets/logo.png` para substituí-lo.
- **Interação direta:** a configuração é feita na própria esfera, arrastando os
  limites da faixa, a margem de alerta e a escala (os campos numéricos
  continuam disponíveis).
- **Detalhe minimalista:** cada sensor abre só com a esfera e um espaço
  tracejado "+" ao lado; tocar nele abre uma galeria de prévias ao vivo.
- **Responsivo de verdade:** o mesmo layout se reorganiza para celular
  (uma esfera por vez), tablet e computador, sem perder informação.

### Em qualquer tela

| Celular | Tablet | Computador |
|:---:|:---:|:---:|
| <img src="docs/screenshots/04-celular-claro-home.jpg" alt="Celular, tema claro" width="190"> | <img src="docs/screenshots/02-tablet-escuro-home.jpg" alt="Tablet, tema escuro" width="260"> | <img src="docs/screenshots/01-desktop-escuro-home.jpg" alt="Computador, tema escuro" width="420"> |
| esferas empilhadas | as três esferas lado a lado | visão completa |

### Tema escuro e tema claro

| Escuro | Claro |
|:---:|:---:|
| <img src="docs/screenshots/02-tablet-escuro-home.jpg" alt="Tema escuro" width="320"> | <img src="docs/screenshots/03-tablet-claro-home.jpg" alt="Tema claro" width="320"> |

### Tela de detalhe

Mínimo, máximo, média, status, faixa e horário da última leitura, mais o
gráfico temporal com a faixa de operação e a linha suavizada. A galeria
"Adicionar a este espaço" oferece prévias ao vivo (valor bruto, esfera,
velocímetro meia-lua, barra com zonas e outras).

| Celular | Tablet | Galeria de widgets |
|:---:|:---:|:---:|
| <img src="docs/screenshots/05-celular-escuro-detalhe.jpg" alt="Detalhe da temperatura no celular" width="220"> | <img src="docs/screenshots/06-tablet-detalhe.jpg" alt="Detalhe da condutividade no tablet" width="300"> | <img src="docs/screenshots/07-tablet-galeria-widgets.jpg" alt="Galeria de widgets no tablet" width="300"> |

### Editor na própria esfera e relatório

| Editor de sensores e faixas | Relatório do período |
|:---:|:---:|
| <img src="docs/screenshots/08-desktop-editor-esfera.jpg" alt="Editor de faixa de operação na esfera" width="420"> | <img src="docs/screenshots/09-desktop-relatorio.jpg" alt="Relatório com resumo estatístico e gráfico" width="520"> |

---

## Funcionalidades

- **Tempo real** com atualização suave (esferas animadas no navegador, ~30 fps).
- **Faixa de operação por sensor** (limite inferior/superior e margem de alerta).
- **Configuração completa pela interface:** adicionar/remover sensores,
  visibilidade, ordem, unidade, escala, canal serial, intervalo de
  atualização e de gravação, retenção do histórico, tema.
- **Histórico em SQLite** (`dados_sensores.db`) com log de eventos de alerta.
- **Relatório por período** com resumo (amostras, mínimo, máximo, média,
  desvio, % normal/atenção/problema) e gráficos; **exportação em CSV, JSON ou
  ZIP**.
- **Aviso de dados simulados** no relatório (a fonte fica registrada em cada
  leitura).
- **Fonte de dados:** simulação ou **Arduino pela porta serial**, com detecção
  automática da porta e reconexão se o cabo for solto (dado antigo aparece
  esmaecido).
- **Modo apresentação** (ícone de olho): oculta os espaços de adição.

## Como rodar

Requer Python 3.10 ou mais recente.

```bash
python -m venv .venv
source .venv/bin/activate        # Windows: .venv\Scripts\activate
pip install -r requirements.txt
python dashboard_sensores.py
```

Abra `http://localhost:8050` no computador, ou `http://IP_DO_PC:8050` no tablet
e no celular (na mesma rede Wi-Fi). O servidor escuta em `0.0.0.0:8050`.

`requirements-lock.txt` é o congelamento exato das versões do ambiente em que
o projeto foi desenvolvido, para quem quiser reproduzi-lo.

## Ligando o Arduino

Na tela de configurações, troque a **fonte de dados** de *Simulação* para
*Arduino (porta serial)*. O dashboard lê **uma linha por leitura**, em um
destes formatos (115200 baud por padrão):

```text
{"temp": 23.5, "turb": 45.2, "cond": 320}     # JSON (recomendado)
temp=23.5,turb=45.2,cond=320                  # pares chave=valor
23.5,45.2,320                                 # posicional (ordem dos sensores)
```

A chave é o **canal serial** de cada sensor (por padrão, o próprio `id`:
`temp`, `turb`, `cond`).

## Configuração

As configurações ficam em `config_dashboard.json`, criado automaticamente na
primeira execução e atualizado pela tela de configurações. Há um exemplo em
[`config_dashboard.example.json`](config_dashboard.example.json); para
começar com ele, copie para `config_dashboard.json`.

Para usar sua própria logo, coloque `logo.png` (ou `.svg`, `.jpg`, `.webp`)
em `assets/`.

## Estrutura

```
dashboard-sensores/
├── dashboard_sensores.py          # aplicação completa (Dash + Flask)
├── config_dashboard.example.json  # exemplo de configuração
├── requirements.txt               # dependências mínimas
├── requirements-lock.txt          # versões exatas do ambiente de desenvolvimento
├── assets/                        # coloque logo.png aqui (opcional)
└── docs/screenshots/              # capturas usadas neste README
```

## Notas

- O banco `dados_sensores.db` e o `config_dashboard.json` são gerados em
  tempo de execução e não são versionados.
- O servidor roda com `debug=False` de propósito: o reloader do modo debug
  duplicaria as threads de aquisição e gravação.
- Sem autenticação: use apenas em rede local confiável.

## Licença

MIT. Veja [`LICENSE`](LICENSE).
