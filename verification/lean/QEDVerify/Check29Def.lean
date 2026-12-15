/-
Verified checker for the "patch cover" search (code29, code30): definitions.

Everything the executable `check29` runs is defined here.  This file imports Lean core only
(never Mathlib), so that it compiles to native code.  The soundness theorem
`QEDVerify.Check29.check29_sound` (file `Check29Sound.lean`) is about these very definitions.

## The search (see `verification/rules/BY_CODE.md` for the solver's method)

One sector: syndrome rows `R` (`hx` for sector Z), stabilizer rows `S`.

* **Patches.**  The table `rowIdx` names nine rows for every (layer `l < 2`, patch `t < N`); every
  qubit `q` has a patch `pa q` in layer 0 and a patch `pb q` in layer 1, and a local syndrome
  (nine bits) in each.  `geomOK` tests on the file: the nine rows of a patch contain only qubits
  of that patch, the local syndrome of a qubit says exactly on which of the nine rows it lies,
  and the local syndromes of the qubits of one patch are nonzero and pairwise distinct.  Hence a
  word with zero syndrome has no patch with exactly one or two qubits, and a word of weight `≤ W`
  occupies at most `W / 3` patches in each layer.
* **Cover.**  `mkCover` (untrusted greedy construction, the solver's) produces a list of blocks,
  each a set of `p` patches.  Job 0 (`coverOK`) verifies by enumeration that every set of at most
  `W / 3` patches lies in a block.  Job `j + 1` takes the `j`-th block `A` for layer 0 and runs
  over all blocks `B` for layer 1 (`visit`, a depth-first walk that shares prefixes of `B`).
* **Rectangle.**  For the qubits `q` with `pa q ∈ A` and `pb q ∈ B` the rows
  `gen q = 2^q + (label of q) · 2^n + (syndrome column of q) · 2^(n+m)` are put through one
  echelon elimination by leading bit (`St.add`): a row that reduces below `2^n` is an *output*
  (a zero-syndrome word with label zero); a pivot whose leading bit is among the `m` label bits
  is a zero-syndrome word with a nonzero label; the other pivots carry syndrome.  Every
  zero-syndrome word of the rectangle is (sum of a set of label pivots) + (sum of outputs).
* **Labels.**  `labelOK` tests on the file that every zero-syndrome word with label zero is a sum
  of stabilizer rows: the elimination of all `n` rows is run once and each of its outputs is
  reduced to zero by an echelon basis of the stabilizer rows (`inSpan`).  No other property of
  the labels is used, so the way they are computed (`buildBase`) is not trusted.
* **Cosets.**  For every sum `w` of label pivots with a nonzero label (`classList`), the coset
  `w + ⟨outputs⟩` must contain no word of weight `≤ W`: depth-first search over the outputs with
  the frozen-coordinate bound (`cosetQ`, at most `qLimit` nodes); if that is cut short, the same
  search without limit (`cosetF`) on a basis obtained from the outputs by row additions chosen to
  freeze large classes of equal columns early (`metric`).

Nothing about the code is assumed: `checkInput` tests every fact the proof uses.
-/
import Lean.Data.Json

namespace QEDVerify.Check29

/-! ## Input -/

/-- The part of an input file that defines the code. -/
structure CodeFile where
  n : Nat
  hx : List (List Nat)
  hz : List (List Nat)

/-- Parse `{"n": …, "hx": [[…], …], "hz": [[…], …], …}` with Lean's JSON parser. -/
def parseCode (s : String) : Except String CodeFile := do
  let j ← Lean.Json.parse s
  let n ← j.getObjValAs? Nat "n"
  let hx ← j.getObjValAs? (List (List Nat)) "hx"
  let hz ← j.getObjValAs? (List (List Nat)) "hz"
  pure ⟨n, hx, hz⟩

/-- The sector that is searched.  `Z`: operators with zero `hx`-syndrome modulo the span of
`hz`.  `X`: zero `hz`-syndrome modulo the span of `hx`. -/
inductive Sec where
  | Z
  | X
  deriving DecidableEq, Repr

/-- The syndrome rows of a sector. -/
def hRows (f : CodeFile) : Sec → List (List Nat)
  | .Z => f.hx
  | .X => f.hz

/-- The stabilizer rows of a sector. -/
def sRows (f : CodeFile) : Sec → List (List Nat)
  | .Z => f.hz
  | .X => f.hx

/-! ## Bit masks and echelon elimination -/

/-- The mask with the bits of a list of positions. -/
def maskOf (l : List Nat) : Nat := l.foldl (fun a q => a ||| (1 <<< q)) 0

/-- `x < 2 ^ off`, computed without building the power. -/
def low (off x : Nat) : Bool := x == 0 || decide (x.log2 < off)

/-- Reduce `row` by the pivots: as long as the leading bit of `row` is at position `off + j`
and `piv[j]` is not zero, add `piv[j]`. -/
def reduce (piv : Array Nat) (off : Nat) : Nat → Nat → Nat
  | 0, row => row
  | fuel + 1, row =>
    if low off row then row
    else
      let p := piv.getD (row.log2 - off) 0
      if p == 0 then row else reduce piv off fuel (row ^^^ p)

/-- State of an elimination: `piv[j]` is zero or a row with leading bit `off + j`; `outs` are the
rows that reduced below `2 ^ off`; `bad` is set if a row could not be stored. -/
structure St where
  piv : Array Nat
  outs : List Nat
  bad : Bool

def St.init (size : Nat) : St := { piv := Array.replicate size 0, outs := [], bad := false }

/-- Present one row to the elimination. -/
def St.add (off : Nat) (st : St) (row : Nat) : St :=
  let r := reduce st.piv off (st.piv.size + 1) row
  if low off r then { st with outs := r :: st.outs }
  else
    let j := r.log2 - off
    if decide (j < st.piv.size) && st.piv.getD j 0 == 0 then
      { st with piv := st.piv.setIfInBounds j r }
    else { st with bad := true }

/-! ## Words as arrays of 60-bit chunks -/

/-- A word: bit `i` is bit `i % 60` of entry `i / 60`. -/
abbrev Chunks := Array Nat

def toChunks (nw : Nat) (x : Nat) : Chunks :=
  Array.ofFn (n := nw) fun k => (x >>> (60 * k.val)) &&& 1152921504606846975

def cbit (a : Chunks) (i : Nat) : Bool := (a.getD (i / 60) 0).testBit (i % 60)

def cxor (nw : Nat) (a b : Chunks) : Chunks :=
  Array.ofFn (n := nw) fun k => a.getD k.val 0 ^^^ b.getD k.val 0

def cor (nw : Nat) (a b : Chunks) : Chunks :=
  Array.ofFn (n := nw) fun k => a.getD k.val 0 ||| b.getD k.val 0

/-- Number of set bits among the lowest `fuel` bits. -/
def popSlow : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => x % 2 + popSlow fuel (x / 2)

/-- Table of the number of set bits of the numbers below `2^16`. -/
def popTbl : ByteArray := ByteArray.mk (Array.ofFn (n := 65536) fun i => (popSlow 16 i.val).toUInt8)

def pop16 (x : Nat) : Nat := (popTbl.get! x).toNat

/-- Number of set bits among the lowest 60 bits. -/
def pop60 (c : Nat) : Nat :=
  pop16 (c &&& 65535) + pop16 ((c >>> 16) &&& 65535) + pop16 ((c >>> 32) &&& 65535) +
    pop16 ((c >>> 48) &&& 4095)

/-- The number of positions below `60 k` that are set in `a` and not in `u`. -/
def cwtAndNot (a u : Chunks) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let x := a.getD k 0
    cwtAndNot a u k + pop60 (x ^^^ (x &&& u.getD k 0))

/-! ## Coset search -/

/-- Generators with, for each, the union of the supports of it and of all later generators. -/
abbrev Chain := List (Chunks × Chunks)

def topU : Chain → Chunks
  | [] => #[]
  | (_, u) :: _ => u

def mkChain (nw : Nat) : List Chunks → Chain
  | [] => []
  | s :: rest =>
    let r := mkChain nw rest
    (s, cor nw s (topU r)) :: r

/-- Search of the coset `x + ⟨generators of the chain⟩` for a word of weight `≤ W`, with at most
`b` nodes.  Result `0`: a word was found or the budget ran out.  Result `r + 1`: the coset has no
such word, and `r` nodes of the budget are left. -/
def cosetQ (W nw : Nat) : Chain → Chunks → Nat → Nat
  | [], x, b =>
    match b with
    | 0 => 0
    | b' + 1 => if W < cwtAndNot x #[] nw then b' + 1 else 0
  | (s, u) :: rest, x, b =>
    match b with
    | 0 => 0
    | b' + 1 =>
      if W < cwtAndNot x u nw then b' + 1
      else
        match cosetQ W nw rest x b' with
        | 0 => 0
        | r + 1 => cosetQ W nw rest (cxor nw x s) r

/-- The same search without a budget.  Result `0`: a word of weight `≤ W` was found.  Otherwise
`acc` + the number of nodes. -/
def cosetF (W nw : Nat) : Chain → Chunks → Nat → Nat
  | [], x, acc => if W < cwtAndNot x #[] nw then acc + 1 else 0
  | (s, u) :: rest, x, acc =>
    if W < cwtAndNot x u nw then acc + 1
    else
      match cosetF W nw rest x (acc + 1) with
      | 0 => 0
      | r + 1 => cosetF W nw rest (cxor nw x s) (r + 1)

/-! ### Change of basis for the unbounded search

`metricGo` repeats: choose a position `π` (`bestPos`: a position of a largest class of positions
lying on the same set of remaining rows — a heuristic, nothing about it is used in the proof);
take the first remaining row `p` that contains `π` out, and add it to every other remaining row
that contains `π`.  The rows taken out, in this order, followed by whatever remains, span the
same space as the rows given. -/

/-- The set of rows that contain position `π`, as a mask over the list. -/
def sigGo (π : Nat) : List Chunks → Nat → Nat → Nat
  | [], _, acc => acc
  | r :: rs, bit, acc => sigGo π rs (bit <<< 1) (if cbit r π then acc ||| bit else acc)

/-- The positions set in a word. -/
def positions (nw : Nat) (a : Chunks) : List Nat :=
  (List.range nw).flatMap fun k =>
    let c := a.getD k 0
    if c == 0 then [] else ((List.range 60).filter fun j => c.testBit j).map fun j => 60 * k + j

/-- First largest run of equal signatures in a sorted array: a position of it. -/
def scanBest (sigs : Array (Nat × Nat)) : Option Nat := Id.run do
  let mut best : Option Nat := none
  let mut bestCnt := 0
  let mut cur := 0
  let mut curCnt := 0
  let mut curPos := 0
  for (z, π) in sigs do
    if curCnt != 0 && z == cur then
      curCnt := curCnt + 1
    else
      if curCnt > bestCnt then
        bestCnt := curCnt
        best := some curPos
      cur := z
      curCnt := 1
      curPos := π
  if curCnt > bestCnt then
    best := some curPos
  return best

def bestPos (nw : Nat) (rows : List Chunks) : Option Nat :=
  let ps := positions nw (rows.foldl (cor nw) #[])
  let sigs := (ps.map fun π => (sigGo π rows 1 0, π)).toArray.qsort (fun a b => a.1 < b.1)
  scanBest sigs

/-- Take out the first row that contains position `π`. -/
def splitFirst (π : Nat) : List Chunks → Option (Chunks × List Chunks)
  | [] => none
  | r :: rs =>
    if cbit r π then some (r, rs)
    else
      match splitFirst π rs with
      | none => none
      | some (p, rs') => some (p, r :: rs')

def metricGo (nw : Nat) : Nat → List Chunks → List Chunks → List Chunks
  | 0, rows, acc => acc.reverse ++ rows
  | fuel + 1, rows, acc =>
    match bestPos nw rows with
    | none => acc.reverse ++ rows
    | some π =>
      match splitFirst π rows with
      | none => acc.reverse ++ rows
      | some (p, rest) =>
        metricGo nw fuel (rest.map fun r => if cbit r π then cxor nw r p else r) (p :: acc)

def metric (nw : Nat) (rows : List Chunks) : List Chunks := metricGo nw rows.length rows []

/-! ## Counters -/

/-- Counters of a job.  A job is accepted iff `bad = 0`. -/
structure Stats where
  /-- cosets not shown to be free of words of weight `≤ W`; failed states; a failed cover test -/
  bad : Nat := 0
  /-- rectangles (pairs of blocks) -/
  rects : Nat := 0
  /-- rectangles with a label pivot (their kernel is not inside the stabilizer span) -/
  logical : Nat := 0
  /-- cosets searched (sums of label pivots with nonzero label) -/
  classes : Nat := 0
  /-- nodes of the bounded coset search -/
  qnodes : Nat := 0
  /-- cosets handed to the unbounded search -/
  cuts : Nat := 0
  /-- nodes of the unbounded coset search -/
  fnodes : Nat := 0
  /-- rectangles for which the change of basis was computed -/
  mrects : Nat := 0
  /-- edges of the walk over the layer-1 blocks (one patch added to the elimination) -/
  edges : Nat := 0

def Stats.add (a b : Stats) : Stats :=
  { bad := a.bad + b.bad, rects := a.rects + b.rects, logical := a.logical + b.logical
    classes := a.classes + b.classes, qnodes := a.qnodes + b.qnodes, cuts := a.cuts + b.cuts
    fnodes := a.fnodes + b.fnodes, mrects := a.mrects + b.mrects, edges := a.edges + b.edges }

instance : Add Stats := ⟨Stats.add⟩

def Stats.edge (s : Stats) : Stats := { s with edges := s.edges + 1 }

/-! ## One rectangle -/

/-- The bits of `w` below position `n`. -/
def lowBits (n w : Nat) : Nat := w ^^^ ((w >>> n) <<< n)

/-- Node budget of the bounded coset search. -/
def qLimit : Nat := 32768

/-- One sum of label pivots, given as its label and its word: nothing to do if the label is
zero; otherwise the coset of the word under the outputs must have no word of weight `≤ W`. -/
def leafStats (W nw : Nat) (chQ : Chain) (chF : Thunk Chain) (cls : Nat × Chunks) : Stats :=
  if cls.1 == 0 then {}
  else
    match cosetQ W nw chQ cls.2 qLimit with
    | r + 1 => { classes := 1, qnodes := qLimit - r }
    | 0 =>
      match cosetF W nw chF.get cls.2 0 with
      | r + 1 => { classes := 1, qnodes := qLimit, cuts := 1, fnodes := r + 1 }
      | 0 => { bad := 1, classes := 1 }

/-- All sums of sublists, each as (sum of the labels, sum of the words). -/
def classList (nw : Nat) : List (Nat × Chunks) → List (Nat × Chunks)
  | [] => [(0, #[])]
  | a :: L =>
    let r := classList nw L
    r ++ r.map fun e => (e.1 ^^^ a.1, cxor nw e.2 a.2)

/-- The label pivots: the nonzero pivots among the first `m`. -/
def labsOf (m : Nat) (piv : Array Nat) : List Nat :=
  ((List.range m).map fun j => piv.getD j 0).filter fun p => p != 0

/-- The test of one rectangle, given the state of its elimination. -/
def inspect (W n m nw : Nat) (st : St) : Stats :=
  if st.bad then { bad := 1 }
  else
    let labs := labsOf m st.piv
    if labs.isEmpty then { rects := 1 }
    else
      let rows := st.outs.map (toChunks nw)
      let chQ := mkChain nw rows
      let chF : Thunk Chain := Thunk.mk fun _ => mkChain nw (metric nw rows.reverse)
      let cls := classList nw (labs.map fun p => (p >>> n, toChunks nw (lowBits n p)))
      let s := cls.foldl (fun acc e => acc + leafStats W nw chQ chF e) {}
      { s with rects := 1, logical := 1, mrects := if s.cuts == 0 then 0 else 1 }

/-! ## The walk over the layer-1 blocks -/

/-- The distinct first elements of the blocks. -/
def heads (blocks : List (List Nat)) : List Nat :=
  blocks.foldl
    (fun acc B =>
      match B with
      | [] => acc
      | x :: _ => if acc.contains x then acc else acc ++ [x])
    []

/-- The tails of the blocks that start with `h`. -/
def tailsOf (h : Nat) (blocks : List (List Nat)) : List (List Nat) :=
  blocks.filterMap fun B =>
    match B with
    | [] => none
    | x :: r => if x == h then some r else none

/-- For every block of length `d`: add its elements to the state one by one with `step`, and
apply `insp` to the result.  Blocks with a common prefix share the work for it. -/
def visit (step : St → Nat → St) (insp : St → Stats) : Nat → List (List Nat) → St → Stats
  | 0, _, st => insp st
  | d + 1, blocks, st =>
    (heads blocks).foldl
      (fun acc h => acc + (visit step insp d (tailsOf h blocks) (step st h)).edge) {}

/-! ## Tables of one sector -/

/-- The tables of one sector (built by `buildBase`, tested by `checkInput`). -/
structure Base where
  /-- number of qubits -/
  n : Nat
  /-- number of label bits -/
  m : Nat
  /-- number of syndrome rows -/
  nR : Nat
  /-- number of patches per layer -/
  N : Nat
  /-- `rowIdx[(l N + t) 9 + j]`: the index of row `j` of patch `t` of layer `l` -/
  rowIdx : Array Nat
  /-- qubit ↦ its patch in layer 0, in layer 1 -/
  pa : Array Nat
  pb : Array Nat
  /-- qubit ↦ its local syndrome in layer 0, in layer 1 -/
  sa : Array Nat
  sb : Array Nat
  /-- qubit ↦ `2^q + label · 2^n + syndrome column · 2^(n+m)` -/
  gen : Array Nat
  /-- number of 60-bit chunks of a word -/
  nw : Nat

namespace Base

def idx (b : Base) (l t j : Nat) : Nat := b.rowIdx.getD ((l * b.N + t) * 9 + j) 0
def patch (b : Base) (l q : Nat) : Nat := if l = 0 then b.pa.getD q 0 else b.pb.getD q 0
def lsyn (b : Base) (l q : Nat) : Nat := if l = 0 then b.sa.getD q 0 else b.sb.getD q 0
def g (b : Base) (q : Nat) : Nat := b.gen.getD q 0

end Base

/-! ## Checking the tables against the file -/

def allR (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

/-- Row `i` of a list of rows (empty beyond the end). -/
def rowAt (R : List (List Nat)) (i : Nat) : List Nat := R.getD i []

/-- The patch geometry: see the header. -/
def geomOK (R : List (List Nat)) (b : Base) : Bool :=
  allR 2 fun l =>
    (allR b.N fun t => allR 9 fun j =>
      (rowAt R (b.idx l t j)).all fun q => b.patch l q == t && (b.lsyn l q).testBit j) &&
    (allR b.n fun q =>
      b.lsyn l q != 0 && decide (b.lsyn l q < 512) && decide (b.patch l q < b.N) &&
      (allR 9 fun j =>
        !(b.lsyn l q).testBit j || (rowAt R (b.idx l (b.patch l q) j)).contains q) &&
      (allR b.n fun q' =>
        q' == q || b.patch l q' != b.patch l q || b.lsyn l q' != b.lsyn l q))

/-- The rows `gen q`: bit `q` and no other bit below `n`; bit `n + m + i` iff `q` lies on
syndrome row `i`; no bit from `n + m + nR` on. -/
def genOK (R : List (List Nat)) (b : Base) : Bool :=
  allR b.n fun q =>
    low (b.n + b.m + b.nR) (b.g q) &&
    (allR b.n fun q' => (b.g q).testBit q' == (q' == q)) &&
    (allR b.nR fun i => (b.g q).testBit (b.n + b.m + i) == (rowAt R i).contains q)

/-- The elimination of all rows `gen q`. -/
def spanAll (b : Base) : St :=
  (List.range b.n).foldl (fun st q => st.add b.n (b.g q)) (St.init (b.m + b.nR))

/-- Echelon basis of the span of the stabilizer rows. -/
def stabPiv (n : Nat) (S : List (List Nat)) : Array Nat :=
  ((S.map maskOf).foldl (St.add 0) (St.init n)).piv

/-- `true` only if `x` is a sum of the rows the pivots were made from. -/
def inSpan (spiv : Array Nat) (x : Nat) : Bool := reduce spiv 0 (spiv.size + 1) x == 0

/-- Every zero-syndrome word with label zero is a sum of stabilizer rows. -/
def labelOK (S : List (List Nat)) (b : Base) : Bool :=
  let st := spanAll b
  !st.bad && st.outs.all (inSpan (stabPiv b.n S))

/-- A row has no repeated entry. -/
def nodupB (l : List Nat) : Bool :=
  match l with
  | [] => true
  | x :: r => !r.contains x && nodupB r

/-- The two families of rows commute, and no row repeats a qubit or leaves the range. -/
def commOK (f : CodeFile) : Bool :=
  (f.hx.all fun r => nodupB r && r.all fun q => decide (q < f.n)) &&
  (f.hz.all fun r => nodupB r && r.all fun q => decide (q < f.n)) &&
  f.hx.all fun r => f.hz.all fun r' => (r.countP fun q => r'.contains q) % 2 == 0

/-! ## Building the tables (untrusted: everything used is re-checked by `checkInput`) -/

/-- For every qubit the mask of the rows that contain it. -/
def columns (n : Nat) (rows : List (List Nat)) : Array Nat := Id.run do
  let mut col := Array.replicate n 0
  let mut i := 0
  for r in rows do
    for q in r do
      col := col.modify q (fun x => x ||| (1 <<< i))
    i := i + 1
  return col

/-- `layout = 0`: row `j` of patch `t` of layer `l` is row `(9 l + j) N + t` of the file
(code29); `layout = 1`: row `9 (N l + t) + j` (code30). -/
def buildBase (f : CodeFile) (sec : Sec) (layout : Nat) : Base := Id.run do
  let n := f.n
  let R := hRows f sec
  let S := sRows f sec
  let Ra := R.toArray
  let nR := Ra.size
  let N := nR / 18
  let rowIdx : Array Nat := Array.ofFn (n := 2 * N * 9) fun i =>
    let l := i.val / (9 * N)
    let t := (i.val / 9) % N
    let j := i.val % 9
    if layout == 0 then (9 * l + j) * N + t else 9 * (N * l + t) + j
  let mut pa := Array.replicate n N
  let mut pb := Array.replicate n N
  let mut sa := Array.replicate n 0
  let mut sb := Array.replicate n 0
  for l in [0:2] do
    for t in [0:N] do
      for j in [0:9] do
        for q in Ra.getD (rowIdx.getD ((l * N + t) * 9 + j) 0) [] do
          if l == 0 then
            pa := pa.setIfInBounds q t
            sa := sa.modify q (fun x => x ||| (1 <<< j))
          else
            pb := pb.setIfInBounds q t
            sb := sb.modify q (fun x => x ||| (1 <<< j))
  -- vectors of ker S that are independent modulo the span of R: the labels
  let colS := columns n S
  let kS := (List.range n).foldl
    (fun st q => st.add n ((1 <<< q) ||| (colS.getD q 0 <<< n))) (St.init S.length)
  let mut pr := (R.map maskOf).foldl (St.add 0) (St.init n)
  let mut dual : Array Nat := #[]
  for v in kS.outs.reverse do
    if reduce pr.piv 0 (n + 1) v != 0 then
      pr := pr.add 0 v
      dual := dual.push v
  let m := dual.size
  let colR := columns n R
  let dualL := dual.toList
  let gen : Array Nat := Array.ofFn (n := n) fun q =>
    let tag := (dualL.foldl
      (fun (acc : Nat × Nat) v => (if v.testBit q.val then acc.1 ||| acc.2 else acc.1, acc.2 <<< 1))
      (0, 1)).1
    (1 <<< q.val) ||| (tag <<< n) ||| (colR.getD q.val 0 <<< (n + m))
  return { n := n, m := m, nR := nR, N := N, rowIdx := rowIdx, pa := pa, pb := pb, sa := sa
           sb := sb, gen := gen, nw := (n + 59) / 60 }

/-- The tables of a sector: the first layout whose geometry passes the test. -/
def mkBase (f : CodeFile) (sec : Sec) : Base :=
  let b0 := buildBase f sec 0
  if geomOK (hRows f sec) b0 then b0 else buildBase f sec 1

/-- The input test: the tables of the sector are correct for this file, and the checks
commute. -/
def checkInput (f : CodeFile) (sec : Sec) : Bool :=
  let b := mkBase f sec
  b.n == f.n && b.nR == (hRows f sec).length && decide (b.n ≤ 60 * b.nw) &&
    geomOK (hRows f sec) b && genOK (hRows f sec) b && labelOK (sRows f sec) b && commOK f

/-! ## The cover (untrusted construction: job 0 checks that it covers)

The construction repeats the solver's `cover.hpp`: all `p`-subsets in the order produced by
`std::shuffle` with `std::mt19937(1471)` (libstdc++), then greedily a block with the largest
number of not yet covered `k`-subsets. -/

/-- The 32-bit Mersenne twister. -/
structure MT where
  mt : Array UInt32
  idx : Nat

def MT.seed (s : UInt32) : MT := Id.run do
  let mut a := Array.replicate 624 (0 : UInt32)
  a := a.setIfInBounds 0 s
  for i in [1:624] do
    let prev : UInt32 := a.getD (i - 1) 0
    a := a.setIfInBounds i ((1812433253 : UInt32) * (prev ^^^ (prev >>> 30)) + i.toUInt32)
  return ⟨a, 624⟩

def MT.twist (a0 : Array UInt32) : Array UInt32 := Id.run do
  let mut a := a0
  for i in [0:624] do
    let y : UInt32 := (a.getD i 0 &&& 0x80000000) ||| (a.getD ((i + 1) % 624) 0 &&& 0x7fffffff)
    let mut v : UInt32 := a.getD ((i + 397) % 624) 0 ^^^ (y >>> 1)
    if y &&& 1 != 0 then
      v := v ^^^ 0x9908b0df
    a := a.setIfInBounds i v
  return a

def MT.next (g0 : MT) : Nat × MT :=
  let g := if g0.idx ≥ 624 then ⟨MT.twist g0.mt, 0⟩ else g0
  let y : UInt32 := g.mt.getD g.idx 0
  let y := y ^^^ (y >>> 11)
  let y := y ^^^ ((y <<< 7) &&& 0x9d2c5680)
  let y := y ^^^ ((y <<< 15) &&& 0xefc60000)
  let y := y ^^^ (y >>> 18)
  (y.toNat, ⟨g.mt, g.idx + 1⟩)

/-- A number below `range` (`1 ≤ range ≤ 2^32`): libstdc++'s `uniform_int_distribution` for a
32-bit generator. -/
def MT.uniform (g0 : MT) (range : Nat) : Nat × MT := Id.run do
  let (r, g1) := g0.next
  let mut g := g1
  let mut product := r * range
  let mut lo := product % 4294967296
  if lo < range then
    let threshold := (4294967296 - range) % range
    for _ in [0:1000] do
      if lo < threshold then
        let (r', g') := g.next
        g := g'
        product := r' * range
        lo := product % 4294967296
      else break
  return (product / 4294967296, g)

def swapAt (a : Array Nat) (i j : Nat) : Array Nat :=
  let x := a.getD i 0
  let y := a.getD j 0
  (a.setIfInBounds i y).setIfInBounds j x

/-- libstdc++'s `std::shuffle`. -/
def shuffle (a0 : Array Nat) (g0 : MT) : Array Nat := Id.run do
  let n := a0.size
  let mut a := a0
  let mut g := g0
  if n == 0 then return a
  if 4294967295 / n ≥ n then
    let mut i := 1
    if n % 2 == 0 then
      let (x, g') := g.uniform 2
      g := g'
      a := swapAt a i x
      i := i + 1
    for _ in [0:n] do
      if i ≥ n then break
      let sr := i + 1
      let (x, g') := g.uniform (sr * (sr + 1))
      g := g'
      a := swapAt a i (x / (sr + 1))
      a := swapAt a (i + 1) (x % (sr + 1))
      i := i + 2
  else
    for i in [1:n] do
      let (x, g') := g.uniform (i + 1)
      g := g'
      a := swapAt a i x
  return a

/-- The positions of the set bits of a mask below `2^n`, in increasing order. -/
def bitsOf (n mask : Nat) : List Nat := (List.range n).filter fun i => mask.testBit i

/-- All masks below `2^n` with `p` bits, in increasing order. -/
def subsetMasks (n p : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for s in [0:2 ^ n] do
    if pop60 s == p then
      out := out.push s
  return out

/-- Deposit the bits of `src` at the positions `pos`. -/
def pdep (src : Nat) (pos : List Nat) : Nat :=
  (pos.foldl (fun (acc : Nat × Nat) i =>
    (if acc.2 % 2 == 1 then acc.1 ||| (1 <<< i) else acc.1, acc.2 / 2)) (0, src)).1

/-- The solver's greedy cover of the `k`-subsets of `{0, …, n-1}` by `p`-subsets, as masks. -/
def greedyCover (n k p : Nat) : Array Nat := Id.run do
  let blocks0 := subsetMasks n p
  if k ≥ p then return blocks0
  let blocks := shuffle blocks0 (MT.seed 1471)
  let small := subsetMasks p k
  let extra := subsetMasks (n - k) (p - k)
  let lim := 2 ^ n
  let all := lim - 1
  let ns := small.size
  -- doubly linked lists of blocks by score; `lim` stands for "none"
  let mut score := Array.replicate lim 0
  let mut prev := Array.replicate lim lim
  let mut next := Array.replicate lim lim
  let mut head := Array.replicate (ns + 1) lim
  let mut seen := Array.replicate lim false
  let mut out := #[]
  for b in blocks do
    let h := head.getD ns lim
    prev := prev.setIfInBounds b lim
    next := next.setIfInBounds b h
    if h < lim then
      prev := prev.setIfInBounds h b
    head := head.setIfInBounds ns b
    score := score.setIfInBounds b ns
  let mut s := ns
  for _ in [0:blocks.size + ns + 2] do
    if s == 0 then break
    let b := head.getD s lim
    if b ≥ lim then
      s := s - 1
    else
      out := out.push b
      let bbits := bitsOf n b
      for u in small do
        let t := pdep u bbits
        if !seen.getD t true then
          seen := seen.setIfInBounds t true
          let cbits := bitsOf n (all ^^^ t)
          for e in extra do
            let other := t ||| pdep e cbits
            let old := score.getD other 0
            -- unlink
            let a := prev.getD other lim
            let c := next.getD other lim
            if a < lim then
              next := next.setIfInBounds a c
            else
              head := head.setIfInBounds old c
            if c < lim then
              prev := prev.setIfInBounds c a
            -- link with score `old - 1`
            let h := head.getD (old - 1) lim
            prev := prev.setIfInBounds other lim
            next := next.setIfInBounds other h
            if h < lim then
              prev := prev.setIfInBounds h other
            head := head.setIfInBounds (old - 1) other
            score := score.setIfInBounds other (old - 1)
  return out

/-- The blocks, each as the increasing list of its patches. -/
def mkCover (n k p : Nat) : List (List Nat) :=
  (greedyCover n k p).toList.map (bitsOf n)

/-- Block width (the solver's choice): 8 for sixteen patches and cutoffs 15–26, otherwise
`min N (max k (min 10 (k + 4)))`. -/
def widthOf (N W k : Nat) : Nat :=
  if N == 16 && decide (15 ≤ W) && decide (W ≤ 26) then 8 else min N (max k (min 10 (k + 4)))

/-! ## Jobs -/

/-- Everything a job needs. -/
structure Ctx where
  base : Base
  /-- cutoff -/
  W : Nat
  /-- block width -/
  p : Nat
  /-- the blocks, used for both layers -/
  cover : List (List Nat)

def mkCtx (f : CodeFile) (W : Nat) (sec : Sec) : Ctx :=
  let b := mkBase f sec
  let k := min b.N (W / 3)
  let p := widthOf b.N W k
  { base := b, W := W, p := p, cover := mkCover b.N k p }

/-- Every sublist of `es` with at most `k` elements lies in one of the masks `cs`. -/
def covDFS : List Nat → Nat → List Nat → Bool
  | [], _, cs => !cs.isEmpty
  | e :: es, k, cs =>
    !cs.isEmpty &&
      match k with
      | 0 => true
      | k' + 1 => covDFS es (k' + 1) cs && covDFS es k' (cs.filter fun A => A.testBit e)

/-- Job 0: every set of at most `W / 3` patches lies in a block, and all blocks have `p`
elements. -/
def coverOK (c : Ctx) : Bool :=
  covDFS (List.range c.base.N) (c.W / 3) (c.cover.map maskOf) &&
    c.cover.all fun B => B.length == c.p

/-- The rows `gen q` of the qubits with layer-0 patch in `A`, by layer-1 patch. -/
def rowsAB (b : Base) (A : List Nat) : Array (List Nat) :=
  Array.ofFn (n := b.N) fun t =>
    ((List.range b.n).filter fun q => b.pb.getD q 0 == t.val && A.contains (b.pa.getD q 0)).map
      fun q => b.g q

/-- Add the rows of one layer-1 patch to the elimination. -/
def stepB (off : Nat) (tab : Array (List Nat)) (st : St) (t : Nat) : St :=
  (tab.getD t []).foldl (St.add off) st

/-- All rectangles `(A, B)`, `B` a block. -/
def runA (c : Ctx) (A : List Nat) : Stats :=
  visit (stepB c.base.n (rowsAB c.base A)) (inspect c.W c.base.n c.base.m c.base.nw) c.p c.cover
    (St.init (c.base.m + c.base.nR))

/-- The counters of job `j`: job 0 is the test of the cover, job `j + 1` runs block `j` (all
counters zero if there is no such block). -/
def jobStats (c : Ctx) (j : Nat) : Stats :=
  match j with
  | 0 => if coverOK c then {} else { bad := 1 }
  | j' + 1 =>
    match c.cover[j']? with
    | some A => runA c A
    | none => {}

/-! ## The functions of the soundness theorem -/

/-- Number of jobs for cutoff `W` in a sector. -/
def numJobs (f : CodeFile) (W : Nat) (sec : Sec) : Nat := (mkCtx f W sec).cover.length + 1

/-- Job `j` found nothing that could be a logical operator of weight `≤ W`. -/
def checkJob (f : CodeFile) (W : Nat) (sec : Sec) (j : Nat) : Bool :=
  (jobStats (mkCtx f W sec) j).bad == 0

end QEDVerify.Check29
