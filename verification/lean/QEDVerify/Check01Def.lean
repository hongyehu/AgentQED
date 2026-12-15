/-
Verified checker for the "slices and cycles" search (code1, code2): the definitions that the
executable `check01` runs.  No Mathlib here; the soundness proof is `Check01Sound.lean`.

Input: a CSS code `{"n", "hx", "hz"}` and a sector (`sx = true`: X-type operators, syndrome
rows `hz`, stabilizer rows `hx`; `sx = false`: Z-type operators, syndrome rows `hx`,
stabilizer rows `hz`).

* `mkTables f sx`   builds, without any guarantee, the slice coordinates of the lifted
                     8×8×8 grid, incidence lists, distance tables, an echelon basis.
* `inputOK f sx T`  tests on the file everything the search rules assume about these tables
                     (see the list at `inputOK`).  `checkInput f sx = inputOK f sx (mkTables f sx)`.
* `runJob T W j`    one job: a root of the two-slice search (pair of slices, anchored least
                     position) or a root of the cycle search (slice, anchored least position
                     of a shortest cycle, its length).  The result is a number: `≥ BIG` means
                     "not excluded" (a candidate that is not shown to be a stabilizer, or fuel
                     exhausted); otherwise it is `nodes + CAND * candidates`.
* `checkJob f W sx j = decide (runJob (mkTables f sx) W j < BIG)`.

Slice coordinates (same convention as the solver's `prep.py`): a qubit is `(a, p)`, slice
`a < 8`, position `p < P = 64 L`; `T.q a p` is its number in the file, `T.u a p < 8 L` and
`8 L ≤ T.v a p < 16 L` are the two vertices of the slice graph `G_a` that the edge `p` joins.
-/
import Lean.Data.Json

namespace QEDVerify.Check01

/-! ## Input file -/

/-- The part of an input file that defines the code. -/
structure CodeFile where
  n : Nat
  hx : List (List Nat)
  hz : List (List Nat)

/-- Parse `{"n", "hx", "hz", …}` with Lean's JSON parser. -/
def parseCode (s : String) : Except String CodeFile := do
  let j ← Lean.Json.parse s
  let n ← j.getObjValAs? Nat "n"
  let hx ← j.getObjValAs? (List (List Nat)) "hx"
  let hz ← j.getObjValAs? (List (List Nat)) "hz"
  pure ⟨n, hx, hz⟩

/-- Syndrome rows of the sector. -/
def checks (f : CodeFile) (sx : Bool) : List (List Nat) := if sx then f.hz else f.hx

/-- Stabilizer rows of the sector. -/
def stabs (f : CodeFile) (sx : Bool) : List (List Nat) := if sx then f.hx else f.hz

/-! ## Small tools -/

/-- `p i` for all `i < n`. -/
@[specialize] def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allLt n p

/-- `p i` for some `i < n`. -/
@[specialize] def anyLt : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p n || anyLt n p

/-- Results `≥ BIG` mean "not excluded". -/
def BIG : Nat := 4611686018427387904

/-- Weight of one candidate in a result. -/
def CAND : Nat := 17592186044416

/-- `f 0 + … + f (n-1)`, stopping once the sum reaches `BIG`. -/
@[specialize] def sumLt : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => let s := sumLt n f; if BIG ≤ s then s else s + f n

/-- `x ∈ l`. -/
def mem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: l => x == y || mem x l

/-- Flip membership of `x` in the list `l`. -/
def toggle (l : List Nat) (x : Nat) : List Nat := if l.contains x then l.erase x else l ++ [x]

def sameSet (a b : List Nat) : Bool := a.all b.contains && b.all a.contains

def nodupB : List Nat → Bool
  | [] => true
  | x :: l => !l.contains x && nodupB l

/-! ## Membership in the stabilizer span (vectors are bit sets stored in a `Nat`) -/

def bitsOf (l : List Nat) : Nat := l.foldl (fun w q => w ||| (1 <<< q)) 0

/-- Reduce `w` by the stored vectors; `true` only if it reaches zero. -/
def reduceB (basis : Array Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, w =>
    if w = 0 then true
    else
      let b := basis[w.log2]!
      if b = 0 then false else reduceB basis fuel (w ^^^ b)

def insertB (basis : Array Nat) : Nat → Nat → Array Nat
  | 0, _ => basis
  | fuel + 1, w =>
    if w = 0 then basis
    else
      let p := w.log2
      let b := basis[p]!
      if b = 0 then basis.set! p w else insertB basis fuel (w ^^^ b)

def mkBasis (n : Nat) (rows : List (List Nat)) : Array Nat :=
  rows.foldl (fun B r => insertB B (n + 1) (bitsOf r)) (Array.replicate n 0)

/-! ## Tables -/

structure Tabs where
  n : Nat
  L : Nat
  P : Nat
  side : Nat
  VV : Nat
  step : Nat
  gq : Array Nat
  gu : Array Nat
  gv : Array Nat
  slA : Array Nat
  psA : Array Nat
  inc : Array Nat
  distB : ByteArray
  stabA : Array (List Nat)
  sqA : Array (List Nat)
  basis : Array Nat
  rowPos : Array Nat
  rowU : Array Nat
  rowV : Array Nat

namespace Tabs

@[inline] def q (T : Tabs) (a p : Nat) : Nat := T.gq[a * T.P + p]!
@[inline] def u (T : Tabs) (a p : Nat) : Nat := T.gu[a * T.P + p]!
@[inline] def v (T : Tabs) (a p : Nat) : Nat := T.gv[a * T.P + p]!
@[inline] def sl (T : Tabs) (x : Nat) : Nat := T.slA[x]!
@[inline] def ps (T : Tabs) (x : Nat) : Nat := T.psA[x]!
@[inline] def incAt (T : Tabs) (a x i : Nat) : Nat := T.inc[(a * T.VV + x) * 8 + i]!
@[inline] def dist (T : Tabs) (a s w : Nat) : Nat := (T.distB.get! ((a * T.VV + s) * T.VV + w)).toNat
@[inline] def stabRow (T : Tabs) (i : Nat) : List Nat := T.stabA[i]!
@[inline] def sqL (T : Tabs) (x : Nat) : List Nat := T.sqA[x]!

/-- Position label, U-vertex label and V-vertex label of a qubit. -/
def cu (T : Tabs) (x : Nat) : Nat × Nat := (T.sl x, T.u (T.sl x) (T.ps x))
def cv (T : Tabs) (x : Nat) : Nat × Nat := (T.sl x, T.v (T.sl x) (T.ps x))

/-- The fibre shift by one on positions and on vertices. -/
def sh (T : Tabs) (p : Nat) : Nat := (p / T.L) * T.L + (p % T.L + 1) % T.L
def tau (T : Tabs) (x : Nat) : Nat := T.q (T.sl x) (T.sh (T.ps x))

def isStab (T : Tabs) (qs : List Nat) : Bool := reduceB T.basis (T.n + 1) (bitsOf qs)

end Tabs

/-! ## Construction of the tables (nothing is assumed about its result) -/

def kappa (sx : Bool) (x : Nat) : Nat × Nat × Nat :=
  let a0 := x % 8
  let a1 := (x / 8) % 8
  let a2 := x / 64
  if sx then
    let g := fun i => ((a0 >>> i) % 2) + 2 * ((a1 >>> i) % 2) + 4 * ((a2 >>> i) % 2)
    (g 0, g 1, g 2)
  else (a0, a1, a2)

def axisOf (sx : Bool) (x y : Nat) : Nat :=
  let (a, b, _) := kappa sx x
  let (a', b', _) := kappa sx y
  if a != a' then 0 else if b != b' then 1 else 2

def insertSorted (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: l => if x.1 ≤ y.1 then x :: y :: l else y :: insertSorted x l

def shiftTest (T : Tabs) (st : List (List Nat)) : Bool :=
  allLt 8 (fun a => allLt T.P fun p =>
    T.u a (T.sh p) == T.sh (T.u a p) && T.v a (T.sh p) == T.sh (T.v a p)) &&
  st.all fun g =>
    let g' := g.map T.tau
    match g' with
    | [] => true
    | x :: _ => (T.sqL x).any fun i => sameSet (T.stabRow i) g'

def bfsRow (P VV : Nat) (gu gv inc : Array Nat) (a t : Nat) : Array Nat := Id.run do
  let mut ds : Array Nat := Array.replicate VV 255
  let mut que : Array Nat := Array.replicate VV 0
  let mut head := 0
  let mut tail := 1
  que := que.set! 0 t
  ds := ds.set! t 0
  for _ in [0:VV] do
    if head < tail then
      let x := que[head]!
      head := head + 1
      for i in [0:8] do
        let p := inc[(a * VV + x) * 8 + i]!
        let w := gu[a * P + p]! + gv[a * P + p]! - x
        if ds[w]! > ds[x]! + 1 then
          ds := ds.set! w (ds[x]! + 1)
          que := que.set! tail w
          tail := tail + 1
  return ds

def mkTables0 (f : CodeFile) (sx : Bool) : Tabs := Id.run do
  let n := f.n
  let L := n / 512
  let P := 64 * L
  let side := 8 * L
  let VV := 2 * side
  let chk := checks f sx
  let st := stabs f sx
  -- offsets of the base points on their three lines, and the row of each kind through a qubit
  let mut off : Array Nat := Array.replicate (512 * 3) 0
  let mut rowPos : Array Nat := Array.replicate n 0
  let mut rowU : Array Nat := Array.replicate n 0
  let mut rowV : Array Nat := Array.replicate n 0
  let mut ri := 0
  for row in chk do
    let sites := row.foldl (fun l x => insertSorted (x / L, x % L) l) []
    match sites with
    | (b0, t0) :: (b1, _) :: _ =>
      let ax := axisOf sx b0 b1
      for (b, t) in sites do
        off := off.set! (b * 3 + ax) ((t + L - t0) % L)
      for x in row do
        if ax == 0 then rowPos := rowPos.set! x ri
        else if ax == 2 then rowU := rowU.set! x ri
        else rowV := rowV.set! x ri
    | _ => pure ()
    ri := ri + 1
  -- the grid
  let mut gq : Array Nat := Array.replicate (8 * P) 0
  let mut gu : Array Nat := Array.replicate (8 * P) 0
  let mut gv : Array Nat := Array.replicate (8 * P) 0
  let mut slA : Array Nat := Array.replicate n 0
  let mut psA : Array Nat := Array.replicate n 0
  for base in [0:512] do
    let (a, b, c) := kappa sx base
    let oa := off[base * 3]!
    let ob := off[base * 3 + 1]!
    let oc := off[base * 3 + 2]!
    for t in [0:L] do
      let h := (t + oa) % L
      let p := (b * 8 + c) * L + t
      let x := base * L + h
      gq := gq.set! (a * P + p) x
      gu := gu.set! (a * P + p) (b * L + (h + L - oc) % L)
      gv := gv.set! (a * P + p) ((8 + c) * L + (h + L - ob) % L)
      slA := slA.set! x a
      psA := psA.set! x p
  -- incidence lists
  let mut inc : Array Nat := Array.replicate (8 * VV * 8) 0
  let mut deg : Array Nat := Array.replicate (8 * VV) 0
  for a in [0:8] do
    for p in [0:P] do
      for x in [gu[a * P + p]!, gv[a * P + p]!] do
        let d := deg[a * VV + x]!
        if d < 8 then
          inc := inc.set! ((a * VV + x) * 8 + d) p
          deg := deg.set! (a * VV + x) (d + 1)
  -- all-pairs distances in every slice graph
  let mut distA : Array UInt8 := Array.replicate (8 * VV * VV) 255
  for a in [0:8] do
    for t in [0:VV] do
      let ds := bfsRow P VV gu gv inc a t
      for w in [0:VV] do
        distA := distA.set! ((a * VV + t) * VV + w) (ds[w]!).toUInt8
  -- stabilizer rows through each qubit
  let mut sqA : Array (List Nat) := Array.replicate n []
  let mut si := 0
  for g in st do
    for x in g do
      sqA := sqA.set! x (si :: sqA[x]!)
    si := si + 1
  return { n := n, L := L, P := P, side := side, VV := VV, step := L, gq := gq, gu := gu, gv := gv,
           slA := slA, psA := psA, inc := inc, distB := ByteArray.mk distA, stabA := st.toArray,
           sqA := sqA, basis := #[], rowPos := rowPos, rowU := rowU, rowV := rowV }

/-- The tables of the code in `f`.  `step` is 1 if the fibre shift passes `shiftTest`,
otherwise `L` (no symmetry used). -/
def mkTables (f : CodeFile) (sx : Bool) : Tabs :=
  let T0 := mkTables0 f sx
  { T0 with step := if shiftTest T0 (stabs f sx) then 1 else T0.L,
            basis := mkBasis f.n (stabs f sx) }

/-! ## What is tested on the input -/

def sameOn {β : Type} [BEq β] (lab : Nat → β) : List Nat → Bool
  | [] => true
  | x :: l => l.all fun y => lab y == lab x

def evenLab {β : Type} [BEq β] (l : List β) : Bool := l.all fun y => l.count y % 2 == 0

def coverRow {β : Type} [BEq β] (chk : Array (List Nat)) (lab : Nat → β) (i x : Nat) : Bool :=
  let r := (chk[i]?).getD []
  r.contains x && r.all fun y => lab y == lab x

/-- Everything the search rules assume about the tables, tested on the file:
1. sizes; `step` is 1 or `L`, and if it is 1 the fibre shift preserves the slice graphs and
   the set of stabilizer rows;
2. `(a, p) ↦ T.q a p` and `x ↦ (T.sl x, T.ps x)` are inverse bijections between slice
   coordinates and qubit numbers;
3. vertex numbers: `u < 8L ≤ v < 16L`;
4. every edge is in the incidence lists of its two vertices; no two edges of a slice share
   both vertices;
5. every syndrome row has 8 distinct qubits and lies in one position, one U-vertex or one
   V-vertex; every qubit has such a row of each of the three kinds;
6. every stabilizer row has distinct qubits and satisfies the three kinds of checks;
7. the distance table vanishes on the diagonal and changes by at most one along every edge. -/
def inputOK (f : CodeFile) (sx : Bool) (T : Tabs) : Bool :=
  let chk := (checks f sx).toArray
  -- 1
  (T.n == f.n && T.P == 64 * T.L && T.side == 8 * T.L && T.VV == 2 * T.side &&
    T.n == 8 * T.P && decide (0 < T.L) && (T.step == 1 || T.step == T.L) &&
    (T.step != 1 || shiftTest T (stabs f sx)) && T.stabA.toList == stabs f sx) &&
  -- 2
  allLt T.n (fun x => decide (T.sl x < 8) && decide (T.ps x < T.P) &&
    T.q (T.sl x) (T.ps x) == x) &&
  allLt 8 (fun a => allLt T.P fun p =>
    decide (T.q a p < T.n) && T.sl (T.q a p) == a && T.ps (T.q a p) == p &&
    -- 3
    decide (T.u a p < T.side) && decide (T.side ≤ T.v a p) && decide (T.v a p < T.VV) &&
    -- 4
    anyLt 8 (fun i => T.incAt a (T.u a p) i == p) &&
    anyLt 8 (fun i => T.incAt a (T.v a p) i == p) &&
    allLt 8 (fun i =>
      let p' := T.incAt a (T.u a p) i
      !(T.u a p' == T.u a p && T.v a p' == T.v a p) || p' == p)) &&
  -- 5
  (checks f sx).all (fun r => r.length == 8 && nodupB r && r.all (fun x => decide (x < T.n)) &&
    (sameOn T.ps r || sameOn T.cu r || sameOn T.cv r)) &&
  allLt T.n (fun x => coverRow chk T.ps (T.rowPos[x]!) x && coverRow chk T.cu (T.rowU[x]!) x &&
    coverRow chk T.cv (T.rowV[x]!) x) &&
  -- 6
  (stabs f sx).all (fun g => nodupB g && g.all (fun x => decide (x < T.n)) &&
    evenLab (g.map T.ps) && evenLab (g.map T.cu) && evenLab (g.map T.cv)) &&
  -- 7
  allLt 8 (fun a => allLt T.VV fun s => T.dist a s s == 0 &&
    allLt T.P fun p => decide (T.dist a s (T.u a p) ≤ T.dist a s (T.v a p) + 1) &&
      decide (T.dist a s (T.v a p) ≤ T.dist a s (T.u a p) + 1))

/-! ## Two occupied slices -/

/-- Options of the odd vertex `x` of class `k` (0, 1: U, V of slice `a`; 2, 3: of slice `b`):
incident positions that are not below the root, not selected, not forbidden, and that hit an
odd vertex in every class whose number of odd vertices equals `rem`. -/
def optsA (T : Tabs) (a b floor rem : Nat) (sel forb o0 o1 o2 o3 : List Nat) (k x : Nat) :
    List Nat :=
  ((List.range 8).map (T.incAt (if k < 2 then a else b) x)).filter fun p =>
    decide (floor ≤ p) && !sel.contains p && !forb.contains p &&
    (o0.length != rem || o0.contains (T.u a p)) && (o1.length != rem || o1.contains (T.v a p)) &&
    (o2.length != rem || o2.contains (T.u b p)) && (o3.length != rem || o3.contains (T.v b p))

/-- The option lists of all odd vertices that touch a selected position. -/
def candsA (T : Tabs) (a b floor rem : Nat) (sel forb o0 o1 o2 o3 : List Nat) :
    List (List Nat) :=
  sel.flatMap fun p =>
    (if o0.contains (T.u a p) then [optsA T a b floor rem sel forb o0 o1 o2 o3 0 (T.u a p)]
      else []) ++
    (if o1.contains (T.v a p) then [optsA T a b floor rem sel forb o0 o1 o2 o3 1 (T.v a p)]
      else []) ++
    (if o2.contains (T.u b p) then [optsA T a b floor rem sel forb o0 o1 o2 o3 2 (T.u b p)]
      else []) ++
    (if o3.contains (T.v b p) then [optsA T a b floor rem sel forb o0 o1 o2 o3 3 (T.v b p)]
      else [])

/-- The first list of least length. -/
def pickMin : List (List Nat) → Option (List Nat)
  | [] => none
  | c :: cs =>
    match pickMin cs with
    | none => some c
    | some d => if d.length < c.length then some d else some c

/-- Branch on the options in order; earlier options stay forbidden for the later ones. -/
@[specialize] def childrenA (rec : Nat → List Nat → Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | o :: rest, forb =>
    let s := rec o forb
    if BIG ≤ s then s else s + childrenA rec rest (o :: forb)

/-- Two-slice search: `sel` selected positions, `forb` forbidden ones, `o0 … o3` the odd
vertices of the four classes, `rem` the number of positions that may still be added. -/
def recA (T : Tabs) (a b floor : Nat) :
    Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → Nat
  | 0, _, _, _, _, _, _, _ => BIG
  | fuel + 1, rem, sel, forb, o0, o1, o2, o3 =>
    let m := max (max o0.length o1.length) (max o2.length o3.length)
    if rem < m then 1
    else if m = 0 then
      if T.isStab (sel.flatMap fun p => [T.q a p, T.q b p]) then 1 + CAND else BIG
    else
      let cands := candsA T a b floor rem sel forb o0 o1 o2 o3
      if cands.any List.isEmpty then 1
      else
        match pickMin cands with
        | none => BIG
        | some opts =>
          1 + childrenA (fun o fb =>
            recA T a b floor fuel (rem - 1) (o :: sel) fb (toggle o0 (T.u a o))
              (toggle o1 (T.v a o)) (toggle o2 (T.u b o)) (toggle o3 (T.v b o))) opts forb

def rootA (T : Tabs) (W a b p : Nat) : Nat :=
  if W / 2 = 0 then 0
  else recA T a b p (W + 1) (W / 2 - 1) [p] [] [T.u a p] [T.v a p] [T.u b p] [T.v b p]

/-! ## Three or more occupied slices -/

@[inline] def isUsed (us : ByteArray) (x : Nat) : Bool := us.get! x != 0

def markAll (us : ByteArray) (qs : List Nat) : ByteArray := qs.foldl (fun b x => b.set! x 1) us

/-- No stabilizer row through a new qubit meets the support in more than half of the row. -/
def stabOK (T : Tabs) (us : ByteArray) (qs : List Nat) : Bool :=
  qs.all fun x => (T.sqL x).all fun i =>
    let row := T.stabRow i
    decide (2 * row.countP (isUsed us) ≤ row.length)

/-- The fixpoint properties of a weighted-cost table: at most the distance to the target,
equal on the two ends of every free edge, and 1-Lipschitz from every end of a free edge. -/
def costOK (T : Tabs) (a tgt : Nat) (Z : List Nat) (c : Array Nat) : Bool :=
  allLt T.VV (fun w => decide (c[w]! ≤ T.dist a tgt w)) &&
  Z.all fun p =>
    c[T.u a p]! == c[T.v a p]! &&
    allLt T.VV fun w =>
      decide (c[w]! ≤ c[T.u a p]! + T.dist a (T.u a p) w) &&
      decide (c[w]! ≤ c[T.v a p]! + T.dist a (T.v a p) w)

/-- Relaxed cost of reaching `tgt` when the edges of `Z` are free (not trusted: its result
is used only if `costOK` accepts it). -/
def calcCost (T : Tabs) (a tgt : Nat) (Z : List Nat) : Array Nat := Id.run do
  let VV := T.VV
  let mut c : Array Nat := Array.replicate VV 0
  for w in [0:VV] do
    c := c.set! w (T.dist a tgt w)
  let ends := (Z.flatMap fun p => [T.u a p, T.v a p]).toArray
  let mut ds : Array Nat := ends.map fun x => c[x]!
  let mut changed := true
  for _ in [0:64] do
    if changed then
      changed := false
      for p in Z do
        let d := min c[T.u a p]! c[T.v a p]!
        c := (c.set! (T.u a p) d).set! (T.v a p) d
      for i in [0:ends.size] do
        let x := ends[i]!
        let d := c[x]!
        if d < ds[i]! then
          ds := ds.set! i d
          changed := true
          for w in [0:VV] do
            let e := d + T.dist a x w
            if e < c[w]! then c := c.set! w e
  return c

/-- Enumerate the simple paths from `x` to `tgt` in the slice graph `G_a` that avoid used
edges, the edge `orig` and positions below `floor`, with at most `d` further edges and at
most `fresh` edges at positions that are not in `odd`; `cont` receives each closed cycle (its
positions, last edge first, `orig` last). -/
def pathB (T : Tabs) (a tgt orig floor minLen : Nat) (us : ByteArray) (odd : List Nat)
    (cost : Option (Array Nat)) (cont : List Nat → Nat) :
    Nat → Nat → Nat → Nat → List Nat → List Nat → Nat
  | 0, _, _, _, _, _ => 1
  | d + 1, x, len, fresh, path, vis =>
    if d + 1 < T.dist a tgt x then 1
    else if (match cost with
        | some c => decide (fresh < c[x]!)
        | none => false) then 1
    else
      1 + sumLt 8 fun i =>
        let p := T.incAt a x i
        if decide (p < floor) || p == orig || isUsed us (T.q a p) then 0
        else
          let extra := if mem p odd then 0 else 1
          if fresh < extra then 0
          else
            let nxt := T.u a p + T.v a p - x
            if nxt == tgt then
              if len + 1 < minLen then 0 else cont (p :: path)
            else if d != 0 && !mem nxt vis then
              pathB T a tgt orig floor minLen us odd cost cont d nxt (len + 1) (fresh - extra)
                (p :: path) (nxt :: vis)
            else 0

/-- All simple cycles of `G_a` through the edge `p` with length in `[lo, hi]`. -/
def startB (T : Tabs) (a p lo hi fresh floor : Nat) (us : ByteArray) (odd : List Nat)
    (useCost : Bool) (cont : List Nat → Nat) : Nat :=
  if decide (hi < lo) || isUsed us (T.q a p) then 0
  else
    let tgt := T.u a p
    let cost :=
      if useCost && decide (3 ≤ fresh) then
        let Z := odd.filter fun p' => !isUsed us (T.q a p') && p' != p
        let c := calcCost T a tgt Z
        if costOK T a tgt Z c then some c else none
      else none
    pathB T a tgt p floor lo us odd cost cont (hi - 1) (T.v a p) 1
      (fresh - (if mem p odd then 0 else 1)) [p] [T.v a p]

def evenTest (T : Tabs) (a : Nat) (ul : List Nat) : Bool :=
  ul.all fun p =>
    (ul.countP fun p' => T.u a p' == T.u a p) % 2 == 0 &&
    (ul.countP fun p' => T.v a p' == T.v a p) % 2 == 0

/-- The residual lies in slice `a`: then it is the odd positions placed in that slice. -/
def oneSlice (T : Tabs) (a : Nat) (selQ : List Nat) (us : ByteArray) (ul : List Nat) : Nat :=
  if ul.all (fun p => !isUsed us (T.q a p)) && evenTest T a ul then
    if T.isStab (ul.map (T.q a) ++ selQ) then CAND else BIG
  else 0

/-- Cycle search: `selQ` the qubits chosen so far (a union of cycles), `us` their marks,
`ul` the odd positions, `k` the least cycle length. -/
def subB (T : Tabs) (W k : Nat) : Nat → List Nat → ByteArray → List Nat → Nat
  | 0, _, _, _ => BIG
  | fuel + 1, selQ, us, ul =>
    let rem := W - selQ.length
    let nu := ul.length
    if rem < nu then 1
    else if nu = 0 then (if T.isStab selQ then 1 + CAND else BIG)
    else if rem < k then 1
    else
      let c1 := if k ≤ nu then sumLt 8 (fun a => oneSlice T a selQ us ul) else 0
      if BIG ≤ c1 then c1
      else if rem < 2 * k then 1 + c1
      else
        match ul with
        | [] => BIG
        | p :: _ =>
          1 + c1 + sumLt 8 fun a =>
            startB T a p k (min (W / 2) (rem - k)) ((rem - nu) / 2) 0 us ul true fun cyc =>
              let qs := cyc.map (T.q a)
              let us' := markAll us qs
              if stabOK T us' qs then subB T W k fuel (qs ++ selQ) us' (cyc.reverse.foldl toggle ul)
              else 0

def rootB (T : Tabs) (W a p k : Nat) : Nat :=
  let us0 := ByteArray.mk (Array.replicate T.n 0)
  startB T a p k k k p us0 [] false fun cyc =>
    let qs := cyc.map (T.q a)
    let us' := markAll us0 qs
    if stabOK T us' qs then subB T W k (W + 2) qs us' (cyc.reverse.foldl toggle []) else 0

/-! ## Jobs -/

def pairList : List (Nat × Nat) :=
  (List.range 8).flatMap fun a => ((List.range 8).filter fun b => a < b).map fun b => (a, b)

/-- Number of cycle lengths `k = 4, 6, …, ≤ W / 3`. -/
def numK (W : Nat) : Nat := (W / 3 - 2) / 2

def rootPos (T : Tabs) (r : Nat) : Nat := (r / T.step) * T.L + r % T.step

def numJobsT (T : Tabs) (W : Nat) : Nat := 28 * (64 * T.step) + 8 * (64 * T.step) * numK W

def runJob (T : Tabs) (W j : Nat) : Nat :=
  let R := 64 * T.step
  if j < 28 * R then
    let ab := pairList.getD (j / R) (0, 0)
    rootA T W ab.1 ab.2 (rootPos T (j % R))
  else
    let K := numK W
    let j' := j - 28 * R
    rootB T W (j' / K / R) (rootPos T (j' / K % R)) (2 * (j' % K) + 4)

def checkInput (f : CodeFile) (sx : Bool) : Bool := inputOK f sx (mkTables f sx)

def numJobs (f : CodeFile) (W : Nat) (sx : Bool) : Nat := numJobsT (mkTables f sx) W

def checkJob (f : CodeFile) (W : Nat) (sx : Bool) (j : Nat) : Bool :=
  decide (runJob (mkTables f sx) W j < BIG)

end QEDVerify.Check01
