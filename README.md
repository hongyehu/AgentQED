<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/agentqed-banner-dark.svg">
    <img alt="AgentQED: an adaptive learner for code distance certification at scale" src="assets/agentqed-banner-light.svg" width="760">
  </picture>
</p>

# AgentQED

This repository contains the code and data for our paper
[*Agent Is All You Need: An Adaptive Learner for Code Distance Certification at Scale*](https://arxiv.org/html/2612.06857v1)
by Hong-Ye Hu and Shi-Xin Zhang (2026).

A language-model agent is given the check matrices of a quantum CSS code. It analyses the code's structure,
constructs light logical operators, and writes, benchmarks and runs an exhaustive lower-bound search designed for
that code. Across codes it keeps a persistent memory of notes and programs. The pruning rules of its searches are
proved in Lean 4, and verified checkers re-run the lower-bound searches independently of the agent's programs.

| Folder | Content |
|---|---|
| [`solver/`](solver/) | the agentic solver: give it H_X and H_Z, choose an agent (Codex CLI or Claude Code), and it runs with the memory updated after every code. Includes a minimal example and an offline self-test |
| [`memory/`](memory/) | notes and programs from the pilot and code1–code30, in solve order |
| [`codes/`](codes/) | the input files of the 30 codes (check matrices, plus the published bounds and operators given to the agent) |
| [`results/`](results/) | per code: the bounds, the minimum-weight logical operator found (re-verified), and the certification level |
| [`verification/`](verification/) | the pruning rules found by the agent with their Lean lemmas, the Lean 4 project (lemmas, verified checkers, certificates), and the level-1 / level-2 certification of every lower bound |
| [`assets/`](assets/) | the AgentQED logo and banners (SVG) |

## Results

d = min(d_X, d_Z). Upper bounds are explicit logical operators (in `results/`). L1: the lower bound is machine-checked
at the claimed value (a checked certificate, or a verified checker that accepted at that cutoff). L2 ≥ x: the
pruning rules are proved in Lean and a verified checker accepted at cutoff x, below the claimed bound; the
remaining range relies on the agent's program. † marks a logical operator lighter than any previously published.

Benchmark codes (distances known or new instances):

| Code | Family | [[n, k]] | Agent | Check |
|---|---|---|---|---|
| code1 | Okada–Kasai lift (new instance) | [[16384, 4142]] | 32 | L1 |
| code2 | Okada–Kasai lift (new instance) | [[32768, 8238]] | 32 | L1 |
| code3 | hypergraph product of cyclic codes | [[7938, 72]] | 32 | L1 |
| code4 | 4D toric code, L = 6 | [[7776, 6]] | 36 | L1 |
| code5 | hypergraph product of cyclic codes | [[14450, 128]] | 40 | L1 |

Codes whose distance was open in the literature (published interval as of November 2026; * no published lower
bound):

| Code | Family | [[n, k]] | Published | Agent | Check |
|---|---|---|---|---|---|
| code6 | generalized hypergraph product B3 | [[1270, 28]] | 24 ≤ d ≤ 46 | **42**† | L1 |
| code7 | Kasai pair-partition extension | [[1270, 260]] | 34 ≤ d ≤ 70 | 32 ≤ d ≤ 48† | L1 |
| code8 | lifted product P³⁵₃,₄ | [[875, 35]] | 21 ≤ d ≤ 35 | **35** | L1 |
| code9 | lifted product R²¹₄,₅ | [[861, 45]] | 23 ≤ d ≤ 26 | **26** | L1 |
| code10 | Okada–Kasai lift | [[10240, 4108]] | 18 ≤ d ≤ 32 | **32** | L1 |
| code11 | lifted product M⁴⁵₅,₉ | [[4770, 784]] | 22 ≤ d ≤ 50 | **46**† | L2 ≥ 22 |
| code12 | lifted product P⁹¹₃,₇ | [[5278, 1456]] | 19 ≤ d ≤ 70 | 31 ≤ d ≤ 58† | L2 ≥ 19 |
| code13 | lifted product P⁷⁵₃,₇ | [[4350, 1200]] | 19 ≤ d ≤ 25 | **25** | L1 |
| code14 | generalized bicycle, Z₃₁₅ | [[630, 12]] | 30 ≤ d ≤ 34 | **34** | L1 |
| code15 | generalized bicycle, Z₄₆₅ | [[930, 18]] | 30 ≤ d ≤ 36 | **36** | L1 |
| code16 | generalized bicycle, Z₂₇₉ | [[558, 10]] | 29 ≤ d ≤ 32 | **32** | L1 |
| code17 | bivariate bicycle, Z₁₈×Z₁₅ | [[540, 8]] | 28 ≤ d ≤ 32 | **32** | L1 |
| code18 | bivariate bicycle, Z₂₄×Z₂₄ | [[1152, 4]] | 27 ≤ d ≤ 36 | **36** | L1 |
| code19 | bivariate bicycle, Z₃₆×Z₃₆ | [[2592, 8]] | 27 ≤ d ≤ 36 | **36** | L1 |
| code20 | bivariate bicycle, Z₁₂×Z₃₆ | [[864, 4]] | 27 ≤ d ≤ 40 | **40** | L1 |
| code21 | Okada–Kasai lift, P = 89 | [[1068, 362]] | 26 ≤ d ≤ 84 | 32 ≤ d ≤ 34† | L2 ≥ 26 |
| code22 | Okada–Kasai lifted product | [[28800, 62]] | 18 ≤ d ≤ 192 | 54 ≤ d ≤ 144† | L2 ≥ 38 |
| code23 | mitten code | [[1200, 240]] | 15 ≤ d ≤ 20 | **20** | L1 |
| code24 | Kasai affine permutation, P = 768 | [[9216, 4612]] | 18 ≤ d ≤ 24 | **24** | L1 |
| code25 | generalized bicycle A1 | [[254, 28]] | 14 ≤ d ≤ 20 | **20** | L1 |
| code26 | bivariate bicycle, Z₂₈×Z₁₄ | [[784, 24]] | d ≤ 24* | **24** | L1 |
| code27 | bivariate bicycle, Z₂₄×Z₁₂ | [[576, 12]] | d ≤ 32* | **28**† | L1 |
| code28 | bivariate bicycle, Z₁₈×Z₁₈ | [[648, 12]] | d ≤ 36* | **30**† | L1 |
| code29 | quantum Tanner, C₅⋊C₄ | [[720, 6]] | d ≤ 30* | **30** | L1 |
| code30 | quantum Tanner, C₄⋊C₄ | [[576, 28]] | d ≤ 24* | **24** | L1 |

Bold: exact distance. In total: 26 exact distances, 25 of them with a level-1 lower bound; of the 30 lower bounds,
26 are at level 1 and 4 at level 2. For code7 the published lower bound is 34, while the authors' data file
supplied to the agent gives 32. For code14–code17 the table uses QECdb's published lower bounds. The agent
received the challenge certificates (26, 26, 24 and 26). See [`codes/README.md`](codes/README.md) for sources.

## Quick start

On a Linux machine with Python 3, gcc/g++ and an agent CLI (`codex` or `claude`) installed and logged in:

```bash
cd solver
```

```bash
python3 -m agentdist setup
```

```bash
python3 -m agentdist selftest
```

```bash
python3 -m agentdist solve --hx examples/bb72/hx.txt --hz examples/bb72/hz.txt --name bb72 --agent claude --budget 20
```

The agent's commands run in a Landlock sandbox on the compute machine, which can also be a remote server reached
over SSH while the agent CLI runs on a laptop. See [`solver/README.md`](solver/README.md) for input formats, agent
choice, the memory, and outputs.

## Verifying the lower bounds

See [`verification/README.md`](verification/README.md): building the Lean project, auditing its axioms, re-running
the verified checkers on the input files, and the catalogue of pruning rules with their lemmas.

## Citation

If you find AgentQED useful in your research, please consider citing [our paper](https://arxiv.org/abs/2612.06857).

```bibtex
@article{hu2026agentqed,
  title   = {Agent Is All You Need: An Adaptive Learner for Code Distance Certification at Scale},
  author  = {Hu, Hong-Ye and Zhang, Shi-Xin},
  journal = {arXiv preprint arXiv:2612.06857},
  year    = {2026},
  doi     = {10.48550/arXiv.2612.06857},
  url     = {https://arxiv.org/abs/2612.06857}
}
```

## License

The code is available under the [MIT License](LICENSE).
