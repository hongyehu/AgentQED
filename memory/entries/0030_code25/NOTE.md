## Recognise it by

- There are 254 qubits, 127 weight-ten checks per sector, degrees five, ranks 113/113 and 28 encoded qubits. No ten-qubit disjoint checks can partition 254 qubits. Each same-side intersection has size at most one and each cross-intersection has size zero or two. Each Tanner graph has girth six and 8,890 hexagons.
- Write q=127b+t with b in {0,1}. X row i uses i+{0,15,20,28,66} and i+{0,58,59,100,121} in the two blocks. Z rows negate and swap the offsets. Translation by one has order 127 and two orbits. Block swap with t ↦ −t exchanges the exact presentations.
- Library 0018_code14 and related 0019/0020 share the two-block construction. We reused 0018’s polynomial upper-bound code and independent generic checker. Its degree-three polygon search was replaced by cyclic empty-check shortening.

## What worked

- Exact result d_X=d_Z=20. A random systematic information set and collision between two triples on 18 pivot bits found a weight-20 logical. Test each light kernel word modulo the supplied stabilizers and verify it with kit.
- An occupied check has even overlap of at least two, so a weight-W word can occupy at most 5W/2 checks. Summing all checks gives the all-ones vector, forcing even weight.
- Order the syndrome rows by a coprime step. In their binary occupancy sequence subtract the mean and start after a maximum prefix sum. Every cyclic prefix of j rows then contains at most floor(5Wj/254) occupied rows. A simultaneous qubit translation realizes that starting point.
- The loader chooses the step maximizing early unions of check supports. Step 12 erases many distinct qubits in early empty rows. Mark a row allowed only when the prefix count permits it, or force all its qubits to zero. If the current subspace already vanishes there, only the empty branch is needed.
- Store the kernel as four 64-bit coordinate masks per generator, with linear stabilizer-quotient tags. Each erased coordinate removes at most one pivot. Zero tags on the entire basis prove the shortened subspace contains only stabilizers. Enumerate small residual spaces in Gray order.
- Independent proof: a fixed 25-row window at step 12 has some translate with at most floor(25×45/127)=8 occupied rows at W=18. Enumerate every choice of 17 empty rows, solve the surviving syndrome columns from scratch, then test each light word against the stabilizers. This does not use the prefix lemma or logical tags.
- Both solvers independently excluded through 18 in both sectors, found verified weight-20 logicals in both, and found verified weight-ten logicals on both controls. The public certifier and independent generic checker matched at cutoffs six and ten on originals and controls in each sector.

## Measured

- At cutoff ten the one-core generic checker needed 18.9 million Z nodes and 20.1 million X nodes for the original code.

## What did not work

- Unwrapping the circulant polynomials and dividing by their common factor gave a verified weight-38 logical. The information-coordinate search reached the published 20.
- An additional 15,000 sampled information sets found no weight-18 logical. Only the exhaustive searches establish that exclusion.

## How to run the tools

- Run `bash certify.sh code.json Z 19`. Use X to change sector; use cutoff 20 to find a witness. Set QD_THREADS for parallelism. Run `python validate.py code.json answer.json` to regenerate the planted controls, run the public certifier, compare against the generic search and independently verify the witnesses.
- For the independent fixed-window certificate run `kit export code.json --sector Z -o sector.txt`, then `g++ -std=c++17 -O3 -march=native -fopenmp window_audit.cpp -o audit` and `OMP_NUM_THREADS=48 ./audit 18 < sector.txt`. Repeat with X.
- To reproduce the witness hunt, export Z as above, compile collide.cpp with the same flags to a binary named collide, and run `OMP_NUM_THREADS=24 ./collide 20 15000 1500 < sector.txt > candidate.json`. Verify via `kit verify code.json --sector Z --support @candidate.json`.
- The first algebraic candidate can be generated with `python algebra_upper.py code.json Z`.

## Limits

- The public certifier expects two equal cyclic blocks, one free orbit of syndrome rows, odd uniform column degree and at most 256 qubits. It validates these conditions. It reads the actual stabilizers. If their row set breaks translation symmetry it tests every shifted candidate. Runtime depends on the size of the residual kernels.
- The independent audit targets this 254-qubit geometry with 25 rows at step 12, cyclic stabilizer presentation, cutoff at most 20 and residual dimension at most 30. It checks its assumptions and stops on unsupported inputs. The prefix solver is the general certifier.
