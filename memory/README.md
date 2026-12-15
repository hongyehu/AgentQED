# The agent's memory after code1–code30

The [solver](../solver/) reads this memory by default and adds an entry after each solve.
The 31 entries start with the pilot on an Okada–Kasai lift (`0001_kasai-P32-paper`), followed by the five
benchmarks (code1–code5) and the 25 open codes (code6–code30). The harness reconstructed the pilot note
from the run's files. Entry IDs retain their original numbering.

| Path | Content |
|---|---|
| `entries/<NNNN_name>/NOTE.md` | how to recognise the code family, search methods, tool usage and limits |
| `entries/<NNNN_name>/tools/` | the programs that run kept: C++ and Python search programs, `certify.sh` (the lower-bound search the harness re-ran), constructions of light logical operators, helper data |
| `entries/<NNNN_name>/entry.json` | written by the harness, never seen by the agent: the code (fingerprint, n, checks), the result, whether the witness was verified, the trust level of the lower bound, the model, and which entries the run could read |
| `ORDER.json` | the solve order and which entries in this folder were available to each run |
| `HISTORY.md` | generated from `entries/`: what each run added, and for every program whether it is new, identical to an earlier one, or changed from one |

The solver computes `code.id` from `n`, `hx` and `hz` using `fingerprint()` in
[`codes.py`](../solver/qedbench/codes.py). It uses this ID to exclude a code's own entries when solving it again.

## Using it

```bash
cd ../solver
```

```bash
python3 -m agentdist memory
```

```bash
python3 -m agentdist memory --index
```

`--index` prints the index a new run is shown. To solve with this memory but leave it unchanged, use `--no-learn`,
or copy it and pass `--memory <copy>`. The programs read `code.json` from their working directory; each note's
"How to run the tools" section gives the commands.
