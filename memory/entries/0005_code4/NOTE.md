## Recognise it by
- There are 7,776 qubits on the square faces of the periodic 6×6×6×6 grid. Each side has 5,184 checks of weight six, degree four per qubit, and rank 3,885. The code encodes six qubits.
- Index a face of orientation ij at x by 6(x0+L*x1+L²*x2+L³*x3)+p(ij), with p indexing 01,02,03,12,13,23. X-checks are the faces incident to an edge. Z-checks are the boundaries of unit cubes. L=6 here.
- Both sides have four disjoint covering classes (kit's greedy coloring missed them). Same-side check intersections have size at most one; cross-side intersections have size zero or two. Both Tanner girths are six.
- Translations and axis permutations act transitively. Duality sends (x,ij) to (−x,complement(ij)) and exchanges the row sets. Kit found five order-two generators and an exchange.

## What worked
- For each orientation ij, project a face chain onto that coordinate two-torus. At each of its L² cells take parity over the two forgotten coordinates.
- All L² parities coincide on closed chains: adjacent fibres differ by an edge-check sum. The program checks every fibre difference against a representative by binary Gaussian elimination.
- One fibre per orientation pairs trivially with every full cube boundary. The six functionals pair as the identity with the six coordinate-plane cycles. Since the full quotient has dimension six by exact ranks, every nontrivial class has a nonzero parity.
- The L² fibres of an orientation are disjoint. Odd parity in each costs at least L² faces; a coordinate plane attains equality. Duality proves the other sector and is checked by regenerating its rows.
- If some stabilizers are removed, check the missing cube boundaries modulo the supplied rows. A strict span reduction makes at least one missing generator nontrivial. It has weight six.
- Any closed chain of weight below L² belongs to the full boundary space, hence has even weight. Any selected square needs four different neighbouring faces to cancel its four edges. These facts exclude weights below six even on controls.
- Store supports as Python integer bitsets and row spans as dictionaries of highest-pivot vectors; no branching or parallel search is needed.
- Case 0004 inspired the use of factor projections and missing-generator tests. We reused its independent generic.py unchanged. The four-torus certificate is new.

## Measured
- Every cutoff checked 216 fibres (210 equivalence tests), with no support-search nodes. Work growth per cutoff step was 1×. Both sectors excluded through 35 and returned independently verified weight-36 witnesses at 36.
- Both planted controls excluded through five and produced verified weight-six witnesses at cutoff six. After geometry verification, the first missing-row test sufficed in each. The generic search agreed at five and six.

## What did not work
- The greedy check classes did not expose covers, but the exact cubical coordinates exposed the plane projections directly.

## How to run the tools
- Put the three files from tools/ together. Run `bash certify.sh code.json Z 35` or `bash certify.sh code.json X 36`. The last stdout line is JSON.
- Run `python3 generic.py code.json Z 4` for the independent check. Run `kit sym code.json -o sym.json`, then `kit control code.json --sector Z --sym sym.json -o control_Z.json` and `bash certify.sh control_Z.json Z 6`. Repeat for X.

## Limits
- The certifier needs the stated face ordering on an equal-sided periodic four-torus with L≥3, the complete syndrome check set and a subset of the full stabilizer generators. It validates these before returning a verdict. Row order is immaterial. Python integer rank computations limit scaling to large L.
