<img src="../assets/agentqed-logo.svg" alt="AgentQED logo" width="72" align="right">

# The AgentQED solver (`agentdist`)

Give it the two check matrices of a quantum CSS code and choose an agent. A language-model agent studies the
structure of the code, builds a light logical operator from it (upper bound), writes and runs its own exhaustive
search for that code (lower bound), and the harness checks what it can of the result. Every run starts from the
memory that earlier runs left behind, and adds its own note and programs to it when it finishes.

```
input: H_X, H_Z (+ known bounds)                 memory/  (notes + programs of earlier runs)
            │                                          │ read at the start        ▲ written at the end
            ▼                                          ▼                          │
  ┌─ sandbox on the compute side ──────────────────────────────────────────┐     │
  │ 1 structure: symmetry, lifts, products, disjoint check classes          │     │
  │ 2 upper bound: logical operators built from the structure               │     │
  │ 3 lower bound: a search written for this code, with proved pruning      │─────┘
  └─────────────────────────────────────────────────────────────────────────┘
            ▼
  harness: verifies the witness, re-runs the agent's search on planted controls and against a
  reference engine, writes runs/agentdist/<run>/report.md, files the memory entry
```

No distance solver is handed to the agent: everything that searches is written by the agent during its run.

## Install

Requirements:

* **Linux** for the compute side (kernel 6.7 or later for the Landlock sandbox; no root needed), with
  `python3` (3.10+), `gcc`/`g++`, `make`, `rsync`, and internet access once to install Python packages
  (`uv` is used if present, otherwise `pip`).
* **An agent CLI**, installed and logged in, on the machine that drives the run:
  [Codex CLI](https://github.com/openai/codex) (`codex`) or [Claude Code](https://claude.com/claude-code) (`claude`).
* The driver itself needs only Python 3 (standard library), plus `ssh`/`rsync` if the computation runs on
  another machine.

From this folder:

```bash
python3 -m agentdist setup
```

```bash
python3 -m agentdist doctor
```

```bash
python3 -m agentdist selftest
```

`setup` builds the sandbox launcher, the agent's Python environment (`.venv-ai`: numpy, scipy, sympy, networkx,
igraph, python-sat, numba, galois, ldpc, highspy), the reference engine and the agent's utility kit. `doctor`
reports what is installed. `selftest` solves the Steane code with a scripted agent (no language model, no API
key) through the whole pipeline — sandbox, tool bridge, witness verification, post-run checks and memory update —
and prints PASS/FAIL per stage. It works on a throw-away copy of the memory.

## Minimal example

The [[72,12,6]] bivariate bicycle code, given as two dense 0/1 matrices (`examples/bb72/hx.txt`, `hz.txt`):

```bash
python3 -m agentdist solve --hx examples/bb72/hx.txt --hz examples/bb72/hz.txt --name bb72 --agent claude --budget 20 --threads 8
```

The same from Python (`examples/minimal_example.py`):

```python
from agentdist import solve_code

summary = solve_code(hx, hz, name="bb72", agent="codex", budget_min=20, threads=8)
print(summary["answer"])      # {'d': 6, 'd_lower': 6, 'd_upper': 6, 'exact': True, ...}
print(summary["report"])      # runs/agentdist/<run>/report.md
```

`hx`, `hz` may be lists of 0/1 rows, NumPy arrays or SciPy sparse matrices (columns are qubits), or lists of
supports with `supports=True`. The run reads the memory in `../memory/` (what the paper's 30 runs learned: the
agent finds the bivariate-bicycle entries there) and, when it ends, files its own note and programs there as a
new entry.

## Input

| Input | How |
|---|---|
| a code file | `solve code.json` — JSON `{"n": n, "hx": [[...], ...], "hz": [[...], ...]}`, each row the zero-based qubits of one stabilizer generator (the format of `../codes/`) |
| two matrix files | `solve --hx HX --hz HZ` with `.mtx` (MatrixMarket), `.alist`, `.npy` (dense 0/1), `.json` (dense list of rows), or dense 0/1 text (`.txt`, `.csv`, …: one row per line, entries separated by spaces/commas or written together) |
| Python objects | `solve_code(hx, hz, ...)` |
| known bounds | `--known-lower L`, `--known-upper U`: handed to the agent as `published.json`, as the paper did for codes with published bounds. A code file may also carry them in `meta.published` (see `../codes/open/*.json`). The agent's own `d_lower` must still come from its own search |

Sector convention: a Z-type logical operator is a vector in ker(H_X) outside the row space of H_Z; X-type is the
reverse; d = min(d_X, d_Z). `solve` checks H_X·H_Zᵀ = 0 before starting.

## Choosing the agent

| `--agent` | What runs | Default model / effort |
|---|---|---|
| `codex` (default) | Codex CLI, `codex exec` — the agent of the paper's runs | `gpt-6.2-astra`, `xhigh` |
| `claude` | Claude Code, `claude -p` | `claude-fable-5-2`, `xhigh` |
| `selftest` | a scripted agent, no model (tiny codes only, n ≤ 30) | — |

`--model` and `--effort` override the defaults; `AGENTDIST_AGENT=claude` changes the default agent. In every
case the CLI's own shell, file, web and other tools are switched off and it starts in an empty temporary folder;
its only tools are `run`, `write_file` and `read_file` from `qedbench/mcp_bridge.py`, which act in the run's
sandbox. Another agent CLI can be added by writing a command builder and an event parser in
`qedbench/ai_tool.py` (`BACKENDS`); any CLI that can use a stdio MCP server and print timestamped JSON events works.

## The memory

| Option | Effect |
|---|---|
| (default) | read `../memory/` (31 entries: the pilot run and the paper's run on each of code1–code30) and add this run to it |
| `--memory DIR` | use and update another memory folder (an empty or new folder starts from nothing) |
| `--no-learn` | use the memory but add nothing |
| `--no-memory` | no memory at all: solve from scratch, record nothing |

`$AGENTDIST_MEMORY` sets the default folder. After a run the agent's `memory/NOTE.md` and `memory/tools/` become
`<memory>/entries/<NNNN_name>/`, a copy of the whole memory is frozen in `<memory>/history/after-<entry>/`, and
`<memory>/HISTORY.md` is regenerated. Entries are never edited. A run is never shown entries learned on the same
code (same check matrices), so re-solving a code cannot recall its answer; the exception is `--continue-from`, which
continues an earlier run on that code from its bounds, files and entry. Programs of a run whose search fails the
post-run checks are not kept (its note is kept, with a warning).

```bash
python3 -m agentdist memory
```

```bash
python3 -m agentdist memory --history
```

To keep the published memory unchanged, copy it and pass `--memory` (for example `cp -r ../memory ~/my-memory`).

## Where the computation runs

| Layout | Settings |
|---|---|
| one Linux machine (agent CLI and computation together) | nothing: `AGENTDIST_HOST` defaults to `local` |
| agent CLI on a laptop, computation on a Linux server | `export AGENTDIST_HOST=<ssh alias>` and `export AGENTDIST_REMOTE_ROOT=<absolute path for the solver on the server>`, then `python3 -m agentdist setup` copies this folder there and builds it. Needs passwordless SSH. The memory stays on the laptop and is copied to the server before each run |
| a machine without Landlock (macOS, older kernels) | `--sandbox none` (or `AGENTDIST_SANDBOX=none`). The agent's commands then run unconfined in the run's folder, with network access and the rights of your user account. Use it only on a machine where that is acceptable. Untested on macOS |

`AGENTDIST_THREADS` sets the default `--threads`.

## What comes back

`solve` prints a JSON summary and writes `runs/agentdist/<run>/report.md` (answer, time, checks, the structure the
agent found and its method), `record.json` beside it, and `work/`, a copy of the agent's programs.

The upper bound is always a logical operator that the harness verified itself. The lower bound carries one of four
labels:

| `trust` | Meaning |
|---|---|
| `verified` | the claimed lower bound is also reached by the independent reference engine |
| `self-certified` | the agent's program passed every planted control and agreed with the reference engine wherever that engine got to, but the claimed bound goes beyond it. The expected outcome on hard codes |
| `checks-failed` | a control or the comparison failed, or the delivered program found a logical operator below the claimed bound: do not rely on the lower bound |
| `no-certifier` | no usable `certify.sh` was delivered |

A `self-certified` bound is the output of a program nobody has proved correct. Machine-checking it is a separate
step (`../verification/`): the pruning rules are proved in Lean 4 and a verified checker re-runs the search.

Time is reported as thinking + compute; SSH transit, CLI start-up and the post-run checks are excluded.
`runs/`, `results/` and `codes/uploads/` hold your own runs (transcripts included) and are ignored by git.

## Commands

```
python3 -m agentdist solve [CODE | --hx HX --hz HZ] [options]
    --agent codex|claude|selftest   --model M   --effort E
    --budget MIN (60)   --threads N   --attempts K (independent attempts; the best is reported)
    --memory DIR | --no-memory   --no-learn   --known-lower L   --known-upper U   --name LABEL
    --validate full|quick|off       post-run checks of the agent's search program (default full)
    --sandbox landlock|none         --continue-from RUN_ID (continue an earlier run on the same code)   -v
python3 -m agentdist setup | doctor | selftest
python3 -m agentdist memory [--index | --history | --rebuild] [--memory DIR]
python3 -m agentdist playbook       the instructions the agent receives
```

## Reproducing the paper's runs

The 30 input files are in `../codes/` (the open codes carry the published bounds and operators that were given to
the agent). The paper's settings were `--agent codex --model gpt-6.2-astra --effort xhigh --threads 48`, a 3-hour
budget (`--budget 180`) for the open codes, codes solved one at a time in the order of `../memory/ORDER.json`,
each starting from the memory left by the runs before it. To use the corresponding entries from this repository,
copy the directories listed in that code's `seen` field from `../memory/entries/` into `<copy>/entries/` and pass
`--memory <copy>`. Results can vary between runs.

## Layout

| Path | What it is | Shown to the agent? |
|---|---|---|
| `agentdist/` | the driver (`solve.py`), the playbook (`playbook.py`), the memory manager (`library.py`), input formats (`inputs.py`) | the playbook |
| `agentkit/` | utilities for the agent: structure report, symmetries, witness check, quotients, planted controls, a search scaffold with an empty search | yes |
| `aitools/` | a reference search engine (`qd`), used by the post-run checks to cross-check the agent's program at small weights | no |
| `qedbench/` | harness: transport (`transport.py`), agent back ends (`ai_tool.py`), tool bridge (`mcp_bridge.py`), sandboxed execution (`remote_exec.py`), run preparation and witness verification (`remote_side.py`, `codes.py`), post-run checks (`validate_run.py`), scripted test agent (`selftest_agent.py`) | no |
| `sandbox/llbox.c` | the Landlock jail every command of the agent runs in: the run folder is writable, the agent's environment and kit are readable, nothing else; no network | — |
| `scripts/setup.sh` | the build | no |
| `tests/` | `test_exact.py` (reference engine against brute force), `test_validation.sh` (post-run checks accept a correct program and reject broken ones) | no |
| `examples/` | Steane code, the [[72,12,6]] code as dense matrices, `minimal_example.py` | — |

## Tests

Run these commands from `solver/` on the compute machine. If you already ran `python3 -m agentdist setup`,
skip the following build steps. For the reference engine tests alone, you only need the native tools and
`igraph` in the Python environment.

```bash
python3 -m venv .venv-ai
.venv-ai/bin/python -m pip install igraph
make -C aitools
```

The first test compares the reference engine with brute force on the bundled Steane code.
Both sectors should have distance 3.

```bash
.venv-ai/bin/python tests/test_exact.py --cases 1
```

For broader coverage, run the Steane case followed by 99 random small CSS codes.

```bash
.venv-ai/bin/python tests/test_exact.py --cases 100
```

After the full setup, the following test checks that post-run validation accepts a correct program
and rejects broken ones.

```bash
bash tests/test_validation.sh
```
