## Recognise it by
- There are 558 qubits, 279 weight-six checks per sector, rank 274 on each side, column degree three and 10 logical qubits. There are 558 Tanner hexagons on each side, no squares, and 2,511 cross-intersections of size two.
- Qubit 279b+t lies in a cyclic block. X row i uses i+{0,77,177} and i+{0,17,80} in the two blocks. Z rows reverse and swap the shifts. Translation by one has two orbits. Block swap with t -> -t exchanges the exact row sets.
- Neither side has any disjoint covering class. Convolution by 1+x^77+x^177 is invertible on real 279-periodic sequences, forcing any exact cover indicator to be the constant 1/3. The sum of the checks forces even kernel weights.
## What worked
- Started from 0019_code15, also found in 0018_code14. Its loader infers the period and reads all rows. This instance changes both trinomials and the period. No change to the C++ search was needed.
- Pair incidences of the support at every even check. This gives a simple cubic graph on selected qubits. The Moore bound forces a short cycle. Its nonbacktracking Tanner walk contains a simple Tanner cycle of no greater length, measured in qubits.
- Enumerate shortest chordless Tanner polygons with a return-distance bound. Reduce seeds by translations verified on both supplied row sets. Exclude additions that would create a shorter cycle.
- Choose a minimum logical with the fewest qubits in the first block. Complementing any supplied stabilizer cannot decrease this ordered score. Precompute forbidden extensions for all six-bit overlaps.
- Branch on the first remaining chosen qubit of an odd check. Every completion includes one. A proper nonempty kernel subset of a minimum logical would be a smaller logical or a removable stabilizer.
- Pack odd parity constraints with disjoint available variable sets. Each requires a separate added qubit. Tree expansions cancel previously charged variables in pairs using even rows. Charging all the available variables in the participating rows is conservative.
- At zero syndrome test exact GF(2) row-space membership. A verified sector exchange transfers full-code exclusions to the other sector.
## Measured
- Both planted controls yielded verified weight-six logicals. Generic and specialized solvers agreed at four and six in both sectors on both original and planted files. Guided search at 32 found verified logicals in both original sectors with all pruning active.
## What did not work
- Unwrapping the cyclic trinomials at different origins and dividing by their common factor produced a verified Z logical of weight 40. The supplied Z logical weighs 32.
## How to run the tools
- Run `bash certify.sh code.json Z 30`. Substitute X or a planted-control path as needed. The script compiles the solver and uses QD_THREADS.
- Run `python validate.py code.json answer.json` for the sector exchange, planted controls, generic comparisons, and witness-cutoff checks.
- Run `python algebra_upper.py code.json Z > candidate.json`, then `kit verify code.json --sector Z --support @candidate.json` for the independent polynomial construction.
## Limits
- The loader requires six distinct qubits per generator, three incident syndrome checks per qubit and no same-side Tanner squares. Cyclic reduction requires preservation of the actual supplied generator sets. Set exchange must be verified separately for each new code.
