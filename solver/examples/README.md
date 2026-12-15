# Examples

Run everything from the `solver/` folder, after `python3 -m agentdist setup`.

## 1. Check the installation (no language model)

```bash
python3 -m agentdist selftest
```

A scripted agent solves the Steane code (`steane/steane.json`, [[7,1,3]]) through the full pipeline and every stage
is reported as PASS or FAIL. It costs nothing and needs no API key.

## 2. Minimal example: check matrices in, distance out

`bb72/hx.txt` and `bb72/hz.txt` are the check matrices H_X and H_Z of the [[72,12,6]] bivariate bicycle code
(Bravyi et al., Nature 627, 778 (2024)) as dense 0/1 text, one row per stabilizer generator (written by
`bb72/make_bb72.py`). Pick an agent:

```bash
python3 -m agentdist solve --hx examples/bb72/hx.txt --hz examples/bb72/hz.txt --name bb72 --agent codex --budget 20 --threads 8
```

```bash
python3 -m agentdist solve --hx examples/bb72/hx.txt --hz examples/bb72/hz.txt --name bb72 --agent claude --budget 20 --threads 8
```

The agent reads the memory in `../memory/` (31 entries from the paper's runs, several of them bivariate bicycle
codes), finds the structure, constructs a weight-6 logical operator, proves that none of weight ≤ 5 exists with a
search it writes for this code, and leaves a note and its programs as a new memory entry. The printed summary
gives the answer, the trust label of the lower bound and the path of the report.

Add `--no-learn` to leave the memory unchanged, or `--memory DIR` to use your own copy.

## 3. The same from Python

```bash
python3 examples/minimal_example.py --agent codex
```

`minimal_example.py` builds H_X and H_Z as Python lists and calls `agentdist.solve_code(hx, hz, ...)`. NumPy arrays
and SciPy sparse matrices are accepted as well.

## 4. One of the paper's codes

```bash
python3 -m agentdist solve ../codes/open/code26.json --agent codex --budget 60 --threads 48
```

The open codes carry the published bounds and operators that the paper gave the agent. A run on code26 is not shown
the memory entry learned on code26 itself.
