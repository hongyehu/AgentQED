/-
Verified checker for code11, code12, code13 (Lee lifted products over one cyclic coordinate):
definitions.

Everything the executable `check11` runs is defined here.  Lean core and `Std` only (never
Mathlib).  The soundness theorem `QEDVerify.Check11.check11_sound` (`Check11Sound.lean`) is about
these very definitions.

## What is reused

The family has the shape of code8/code9 (`Check08Def.lean`, `Check08v2Def.lean`): qubits
`M · f + t`, fibres in an `a × a` array `U` and a `b × b` array `V`, slices = columns of `U` and
rows of `V`, cells = the rows meeting a U-slice and a V-slice.  The mixed active sets are searched
by the search of generation 2 of that checker (`runMixed`, with its listing, floors, affine
shortcut, majority rule and span test), on tables built here (`mkCtx11`): the builders of
`Check08v2Def` assume at most 64 rows per cell (code11–13 have 45, 91 and 75), so the kernel
certificates are rebuilt with a wider stride.  Every table is re-checked by `checkCtx2` of
generation 2, unchanged.

## What is new: single-slice ("pure") words by an erasure cover

A pure word in a U-slice is a kernel word of the slice map (dimension 184, 364, 300); its kernel
cannot be walked.  Instead (rules C12-R19/R20, C13-R18/R19/R24 of the review):

* **occupied rows** — in a cell whose columns have weight `≤ 2`, a kernel word `x` meets at most
  `|x|` rows (every met row is met at least twice);
* **selector cover** — let `b₀ … b_{k-1}` be masks of rows of that cell (a *group*), and let
  several groups have pairwise disjoint supports and `Σ k ≥ W + 1`.  If `|x| ≤ W`, some group has
  fewer of its rows met by `x` than it has masks, and two of its `2^k` combinations agree on the met
  rows: their sum `s` is a nonzero combination that avoids them, and `x` lies in the domain
  `Dom(s)` = the qubits not in a row of `s`;
* **peeling** — a row with exactly one qubit of the domain cannot contain a qubit of `x`;
* **shortened kernel** — the kernel of the slice map on the domain, with a certificate (basis in
  reduced form on free positions, and a dual table proving the other columns independent) that
  is verified (`chkCertD`); `x` is the sum of the basis vectors at its free positions, so it lies
  in the support of the basis;
* **recursion** — in that support, the cover step is applied again with groups of the met rows
  of some cell, until the shortened kernel has dimension `≤ 16`; then all sums of basis vectors
  are tested.

The top-level groups (for code13 the binary image of a Reed–Solomon code over GF(16), the
selector space of the solver) and every recursive group are built by unverified code; the
checker verifies only what the argument needs (`planOK`: column weight `≤ 2` in the cell,
pairwise disjoint supports, `Σ k ≥ W + 1`).  The top-level combinations are split into jobs.

Nothing here depends on translation symmetry; all `2^k - 1` combinations are run.
-/
import QEDVerify.Check08v2Def
import Std.Data.HashMap

namespace QEDVerify.Check11

open QEDVerify.Check08 QEDVerify.Check08v2

/-! ## Masks -/

/-- `D` without the bits of `m`. -/
def clr (D m : Nat) : Nat := D ^^^ (D &&& m)

/-- `acc` plus the entries `bs[j]` for which bit `i + j` of `c` is set. -/
def xorselAux : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | b :: bs, c, i, acc => xorselAux bs c (i + 1) (if c.testBit i then acc ^^^ b else acc)

/-- The combination `c` of the masks `bs`: the sum of the `bs[i]` with bit `i` of `c` set. -/
def xorsel (bs : List Nat) (c : Nat) : Nat := xorselAux bs c 0 0

/-- The union of a list of masks. -/
def orAll (bs : List Nat) : Nat := bs.foldl (· ||| ·) 0

/-- Run `g` on `c = lo, lo + 1, …, lo + n - 1`. -/
def loopN {α : Type} (g : Nat → α → α) : Nat → Nat → α → α
  | _, 0, st => st
  | lo, n + 1, st => loopN g (lo + 1) n (g lo st)

/-! ## Row masks of the cells -/

/-- `rm[v][e][b]`: the local qubits of slice `v` in row `b` of cell `e`, as a mask. -/
abbrev RowMasks := Array (Array (Array Nat))

def rmAt (rm : RowMasks) (v e b : Nat) : Nat := ((rm.getD v #[]).getD e #[]).getD b 0

/-- The domain `D` without the qubits of the rows `b < nr` of cell `e` selected by `s`. -/
def domSel (rm : RowMasks) (v e nr s D : Nat) : Nat :=
  (List.range nr).foldl (fun D b => if s.testBit b then clr D (rmAt rm v e b) else D) D

/-- One pass of peeling: a row with exactly one qubit of the domain loses it. -/
def peelPass (t : SliceTab) (rm : RowMasks) (v D : Nat) : Nat :=
  (List.range t.E).foldl (fun D e =>
    (List.range (t.rowsAt e).size).foldl (fun D b =>
      let y := rmAt rm v e b &&& D
      if y == 1 <<< y.log2 then D ^^^ y else D) D) D

def peel (t : SliceTab) (rm : RowMasks) (v : Nat) : Nat → Nat → Nat
  | 0, D => D
  | f + 1, D =>
    let D' := peelPass t rm v D
    if D' == D then D else peel t rm v f D'

/-! ## Shortened kernels -/

/-- The bits of `z`, highest first (complete when `z < 2 ^ f`). -/
abbrev bitsOfM (f z : Nat) : List Nat := bitsDesc f z

/-- The syndrome in cell `e` of the slice word with mask `w`, over the set bits of `w`. -/
def sigS (t : SliceTab) (w e : Nat) : Nat :=
  (bitsDesc (t.nQ + 1) w).foldl (fun a l => a ^^^ t.c l e) 0

/-- The sum of the dual sets `dualT[e][b]` over the set bits `(e, b)` of the column of `l`. -/
def solveS (t : SliceTab) (k : KCert) (l : Nat) : Nat :=
  (List.range t.E).foldl (fun a e =>
    (bitsDesc ((t.rowsAt e).size + 1) (t.c l e)).foldl
      (fun a b => a ^^^ (k.dualT.getD e #[]).getD b 0) a) 0

/-- The certificate `k` describes the kernel of the slice map restricted to the domain `D`:
basis vectors inside `D` in reduced form on the free positions, with zero syndrome in every
cell; `nf` = the other positions of `D`; for each of them the dual sets add up to that position
alone on `nf`. -/
def chkCertD (t : SliceTab) (D : Nat) (k : KCert) : Bool :=
  k.basis.length == k.free.length &&
  D >>> t.nQ == 0 &&
  maskOf k.free &&& D == maskOf k.free &&
  k.nf == D ^^^ maskOf k.free &&
  (allR k.basis.length fun i =>
    decide (k.free.getD i 0 < t.nQ) && (k.basis.getD i 0 &&& D == k.basis.getD i 0) &&
    (allR k.basis.length fun j => (k.basis.getD i 0).testBit (k.free.getD j 0) == (i == j)) &&
    (allR t.E fun e => sigS t (k.basis.getD i 0) e == 0)) &&
  (bitsDesc (t.nQ + 1) k.nf).all fun l => (solveS t k l &&& k.nf) == 1 <<< l

/-- Gauss–Jordan elimination of the columns of the domain (untrusted; `chkCertD` checks the
result).  `vec[l]`: the column of `l`, cell `e` in bits `128 e …`. -/
def kernDOrd (t : SliceTab) (vec : Array Nat) (D : Nat) (ord : List Nat) : KCert := Id.run do
  let mut rows : Array (Nat × Nat × Nat) := #[]   -- (vector, combination, pivot bit)
  let mut basis : Array Nat := #[]
  let mut free : Array Nat := #[]
  for l in ord do
    let mut s := vec.getD l 0
    let mut cb := 1 <<< l
    for r in rows do
      if s.testBit r.2.2 then
        s := s ^^^ r.1
        cb := cb ^^^ r.2.1
    if s == 0 then
      basis := basis.push cb
      free := free.push l
    else
      let kb := s.log2
      let s0 := s
      let cb0 := cb
      rows := rows.map fun r => if r.1.testBit kb then (r.1 ^^^ s0, r.2.1 ^^^ cb0, r.2.2) else r
      rows := rows.push (s, cb, kb)
  let mut dualT : Array (Array Nat) := Array.replicate t.E (Array.replicate 128 0)
  for r in rows do
    dualT := dualT.modify (r.2.2 / 128) fun d => d.setIfInBounds (r.2.2 % 128) r.2.1
  let fm := maskOf free.toList
  return { cells := List.range t.E, basis := basis.toList, free := free.toList,
           nf := D ^^^ fm, dualT := dualT }

/-- The elimination in increasing order of the positions. -/
def kernD (t : SliceTab) (vec : Array Nat) (D : Nat) : KCert :=
  kernDOrd t vec D (bitsDesc (t.nQ + 1) D).reverse

/-- Further certificates of the same domain whose free positions are disjoint from the earlier
ones: each elimination takes the earlier free positions first (untrusted; checked by
`infoOK`). -/
def infoChain (t : SliceTab) (vec : Array Nat) (D : Nat) (k1 : KCert) (maxm : Nat) :
    List KCert := Id.run do
  let rest := (bitsDesc (t.nQ + 1) D).reverse
  let mut used : List Nat := k1.free
  let mut usedM : Nat := maskOf k1.free
  let mut out : Array KCert := #[k1]
  for i in [1:maxm] do
    -- a rotation of the remaining order spreads the new free positions
    let others := rest.filter fun l => !usedM.testBit l
    let sh := (i * 37) % (others.length + 1)
    let k := kernDOrd t vec D (used ++ others.drop sh ++ others.take sh)
    if k.free.any (fun l => usedM.testBit l) || k.free.length != k1.free.length then break
    out := out.push k
    used := used ++ k.free
    usedM := usedM ||| maskOf k.free
  return out.toList

/-! ## Rotations of masks of rows -/

/-- Rotation of the bits `b < n` of `x` by `k` places: bit `b` moves to `(b + k) % n`. -/
def rotN (n k x : Nat) : Nat :=
  (List.range n).foldl (fun a b => if x.testBit b then a ||| (1 <<< ((b + k) % n)) else a) 0

/-- Rotation by `k` rows as `k` rotations by one row. -/
def rotIter (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => rotN n 1 (rotIter n k x)

/-- Symmetry of a group of masks under rotation by `k` rows: `img[i]` is the combination of the
masks equal to mask `i` rotated; `ord` rotations give the identity on combinations. -/
structure Sym where
  k : Nat
  img : List Nat
  ord : Nat
  deriving Inhabited

/-- The combination of the rotated masks. -/
def symR (sy : Sym) (cc : Nat) : Nat := xorsel sy.img cc

def iterR (sy : Sym) : Nat → Nat → Nat
  | 0, cc => cc
  | j + 1, cc => iterR sy j (symR sy cc)

/-- `cc ≤ R^j cc` for the `j < f` iterates starting from `d = R^? cc`. -/
def normalAux (sy : Sym) (cc : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | f + 1, d => decide (cc ≤ d) && normalAux sy cc f (symR sy d)

/-- `cc` is the least combination of its orbit under the rotation. -/
def isNormal (sy : Sym) (cc : Nat) : Bool := normalAux sy cc sy.ord cc

/-! ## Plans of the cover step -/

/-- A cover step: a cell and groups of row masks of that cell. -/
structure Plan where
  e : Nat
  groups : List (List Nat)
  deriving Inhabited

/-- Pairwise disjoint supports, given the union of the earlier ones. -/
def disjointFrom : Nat → List (List Nat) → Bool
  | _, [] => true
  | acc, g :: gs => (acc &&& orAll g == 0) && disjointFrom (acc ||| orAll g) gs

/-- A bound for the number of rows of a cell met by a kernel word of weight `≤ W`: `W` if the
columns have weight `≤ 2` in the cell, `W / 2` if they have weight `≤ 1`. -/
def coverNeed (cw W : Nat) : Nat := if cw ≤ 1 then W / 2 else W

/-- The plan is a valid cover step for words of weight `≤ W`. -/
def planOK (t : SliceTab) (W : Nat) (p : Plan) : Bool :=
  decide (p.e < t.E) && decide (t.cwAt p.e ≤ 2) && disjointFrom 0 p.groups &&
    decide (coverNeed (t.cwAt p.e) W + 1 ≤ (p.groups.map List.length).sum)

/-! ## Tables of generation 11 -/

structure Ctx11 where
  c2 : Ctx2
  /-- row masks of every cell of every slice -/
  rm : RowMasks
  /-- `cov[v]`: single-slice words of slice `v` are searched by the cover (else by the kernel
  bases of generation 2) -/
  cov : Array Bool
  /-- `rep[v]`: a cover slice with the same tables as `v` (checked by `chkRep`); the cover of
  `rep[v]` serves every slice of its class -/
  rep : Array Nat
  /-- columns of every slice for the elimination (cell `e` in bits `128 e …`); untrusted -/
  vecs : Array (Array Nat)
  /-- local selector spaces `lmb[len][d]` (untrusted, built on first use) -/
  lmb : Array (Array (Thunk (List Nat)))

namespace Ctx11
def tab (c : Ctx11) (v : Nat) : SliceTab := c.c2.base.tab v
def covAt (c : Ctx11) (v : Nat) : Bool := c.cov.getD v false
def repAt (c : Ctx11) (v : Nat) : Nat := c.rep.getD v 0
/-- The cover slices served by the cover of `r`. -/
def clsOf (c : Ctx11) (r : Nat) : List Nat :=
  (List.range c.c2.base.NS).filter fun v => c.covAt v && c.repAt v == r
end Ctx11

/-! ## Choosing plans (untrusted) -/

/-- Number of set bits (exact for the masks used here). -/
def popN (x : Nat) : Nat := popcChunks 64 x 0

/-- Multiplication in GF(16) = GF(2)[z]/(z⁴ + z + 1). -/
def mul16 (a b : Nat) : Nat := Id.run do
  let mut c := 0
  let mut a := a
  let mut b := b
  for _ in [0:4] do
    if b % 2 == 1 then c := c ^^^ a
    b := b / 2
    a := a * 2
    if a &&& 16 != 0 then a := a ^^^ 19
  return c

def pow16 (i : Nat) : Nat := (List.range i).foldl (fun a _ => mul16 a 2) 1

def parity4 (a : Nat) : Nat := (a % 2 + a / 2 % 2 + a / 4 % 2 + a / 8 % 2) % 2

/-- The mask of the polynomial `c y^e`: at times `5i … 5i+4` (`i < 15`) the four bits of its
value at `α^i` and their parity. -/
def rsMask (c e : Nat) : Nat :=
  (List.range 15).foldl (fun m i =>
    let a := mul16 c (pow16 (i * e % 15))
    let bits := a ||| (parity4 a <<< 4)
    m ||| (bits <<< (5 * i))) 0

/-- The basis of the Reed–Solomon selector space of the solver of code13 (for 75 rows):
`c y^e` with `c ∈ {1, 2, 4, 8}`, `1 ≤ e ≤ full`, and the constant `1` if `extra`. -/
def rsBasis (W : Nat) : List Nat :=
  let full := if W ≤ 19 then 5 else if W ≤ 23 then 6 else if W == 24 then 6 else W / 4 + 1
  let extra := W == 24
  ((List.range full).flatMap fun j => (List.range 4).map fun b => rsMask (1 <<< b) (j + 1)) ++
    (if extra then [rsMask 1 0] else [])

/-- A pseudo-random generator. -/
def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- `d` masks over `len` positions spanning a space of dimension `d` (the `d` unit columns are
among the columns), the best of a few pseudo-random tries by least weight of a nonzero
combination. -/
def localBasis (len d : Nat) : List Nat := Id.run do
  let mut best : List Nat := (List.range d).map fun i => 1 <<< i
  let mut bestScore := 0
  let mut x := 314159 + 67 * len + d
  for _ in [0:12] do
    let mut cols : Array Nat := (Array.range d).map fun i => 1 <<< i
    for _ in [d:len] do
      x := lcg x
      cols := cols.push (1 + (x / 65536) % ((1 <<< d) - 1))
    -- shuffle
    for i' in [0:len] do
      let i := len - 1 - i'
      x := lcg x
      let j := (x / 65536) % (i + 1)
      let ci := cols.getD i 0
      cols := (cols.setIfInBounds i (cols.getD j 0)).setIfInBounds j ci
    let g : List Nat := (List.range d).map fun j =>
      (List.range len).foldl (fun m i => if (cols.getD i 0).testBit j then m ||| (1 <<< i) else m) 0
    let ga := g.toArray
    let mut least := len
    let mut cur := 0
    for i in [1:1 <<< d] do
      -- Gray code: flip the basis vector of the lowest set bit of `i`
      cur := cur ^^^ ga.getD (lowBit i) 0
      let w := popN cur
      if w < least then least := w
    if least > bestScore then
      bestScore := least
      best := g
  return best

/-- A step coprime to `n` near 37 (for a spread order of the rows). -/
def spreadStep (n : Nat) : Nat :=
  match (List.range 64).find? (fun k => Nat.gcd (37 + k) n == 1) with
  | some k => 37 + k
  | none => 1

/-- The plan of the solver's `exactResidual`: a cell, `g` groups of contiguous met rows (in a
spread order), each with a local selector space of dimension `W / g + 1`. -/
def planHeur (c : Ctx11) (W v d live : Nat) : Option Plan := Id.run do
  let t := c.tab v
  let mut best : Option (Nat × Nat × List Nat) := none
  let mut bestScore : Float := -1.0e100
  for e in [0:t.E] do
    if t.cwAt e ≤ 2 then
      let nr := (t.rowsAt e).size
      let st := spreadStep nr
      let pos := ((List.range nr).map fun u => st * u % nr).filter fun b =>
        rmAt c.rm v e b &&& live != 0
      let n := pos.length
      let inc := pos.foldl (fun a b => a + popN (rmAt c.rm v e b &&& live)) 0
      let need := coverNeed (t.cwAt e) W
      for g in [2:(min n (need + 1)) + 1] do
        let tt := need / g
        if tt + 1 ≤ n / g && tt < 13 then
          let lost := (inc.toFloat - n.toFloat) * 0.46 / g.toFloat
          let target := max 10.0 (d.toFloat - 35.0)
          let score := -(Float.abs (lost - target)) * 0.23 - Float.log2 g.toFloat - tt.toFloat
          if score > bestScore then
            bestScore := score
            best := some (e, g, pos)
  match best with
  | none => return none
  | some (e, g, pos) =>
    let n := pos.length
    let dim := coverNeed (t.cwAt e) W / g + 1
    let pa := pos.toArray
    let groups := (List.range g).map fun gi =>
      let lo := n * gi / g
      let hi := n * (gi + 1) / g
      let lb := ((c.lmb.getD (hi - lo) #[]).getD dim (Thunk.pure [])).get
      lb.map fun u => (List.range (hi - lo)).foldl
        (fun m i => if u.testBit i then m ||| (1 <<< pa.getD (lo + i) 0) else m) 0
    return some { e := e, groups := groups }

/-! ### Cyclic selector spaces (untrusted builders) -/

/-- Product of polynomials over GF(2) (bit `i` = coefficient of `xⁱ`). -/
def pmul2 (a b : Nat) : Nat :=
  (List.range (b.log2 + 1)).foldl (fun r i => if b.testBit i then r ^^^ (a <<< i) else r) 0

/-- Quotient of polynomials over GF(2) (the remainder is dropped). -/
def pdiv2 (a b : Nat) : Nat := Id.run do
  let db := b.log2
  let mut q := 0
  let mut r := a
  for _ in [0:a.log2 + 2] do
    if r != 0 && r.log2 ≥ db then
      let sh := r.log2 - db
      q := q ^^^ (1 <<< sh)
      r := r ^^^ (b <<< sh)
  return q

/-- The cyclotomic polynomial `Φ_m` over GF(2), from `x^m + 1 = Π_{d ∣ m} Φ_d`. -/
def cyclo2 : Nat → Nat
  | m => Id.run do
    let mut acc := 1
    for d in [1:m] do
      if m % d == 0 then acc := pmul2 acc (cycloAux d)
    return pdiv2 ((1 <<< m) ||| 1) acc
where
  cycloAux (d : Nat) : Nat := Id.run do
    -- `Φ_d` for `d < m`, computed by the same recursion with a fuel of `d` levels
    let rec go : Nat → Nat → Nat
      | 0, _ => 3
      | f + 1, e => Id.run do
        let mut acc := 1
        for d' in [1:e] do
          if e % d' == 0 then acc := pmul2 acc (go f d')
        return pdiv2 ((1 <<< e) ||| 1) acc
    return go d d

/-- Remainder of polynomials over GF(2). -/
def pmod2 (a b : Nat) : Nat := a ^^^ pmul2 (pdiv2 a b) b

/-- The irreducible factors of `xⁿ + 1` over GF(2) of degree `≤ 12`, by trial division in
increasing degree, and the remaining cofactor if it is not `1`. -/
def factors2 (n : Nat) : List Nat := Id.run do
  let mut f := (1 <<< n) ||| 1
  let mut out : Array Nat := #[]
  for d in [1:13] do
    for i in [0:1 <<< (d - 1)] do
      let p := (1 <<< d) ||| (2 * i + 1)
      for _ in [0:n] do
        if f.log2 ≥ d && pmod2 f p == 0 then
          out := out.push p
          f := pdiv2 f p
  if f != 1 then out := out.push f
  return out.toList

/-- A rotation-invariant space of masks of `n` rows of dimension at least `dim`: the cyclic code
generated by `(xⁿ + 1) / h`, `h` a product of irreducible factors of least total degree `≥ dim`;
its basis `xⁱ g`, `i < deg h`. -/
def cyclicBasis (n dim : Nat) : List Nat := Id.run do
  let phis := factors2 n
  -- least total degree ≥ dim over the subsets
  let k := phis.length
  let mut best := 0
  let mut bestDeg := n + 1
  for sub in [1:1 <<< k] do
    let deg := (List.range k).foldl (fun a i => if sub.testBit i then a + (phis.getD i 0).log2 else a) 0
    if deg ≥ dim && deg < bestDeg then
      best := sub
      bestDeg := deg
  let h := (List.range k).foldl (fun a i => if best.testBit i then pmul2 a (phis.getD i 1) else a) 1
  let g := pdiv2 ((1 <<< n) ||| 1) h
  return (List.range h.log2).map fun i => g <<< i

/-- The top-level plan of a slice for cutoff `W`: cell 0, one group.  For 75 rows the
Reed–Solomon basis of the solver, otherwise `W + 1` pseudo-random masks with unit columns. -/
def topPlan (c : Ctx11) (W v : Nat) : Plan :=
  let t := c.tab v
  let nr := (t.rowsAt 0).size
  if nr == 75 then { e := 0, groups := [rsBasis W] }
  else if (cyclicBasis nr (coverNeed (t.cwAt 0) W + 1)).length ≤ 34 then
    { e := 0, groups := [cyclicBasis nr (coverNeed (t.cwAt 0) W + 1)] }
  else
    let d := coverNeed (t.cwAt 0) W + 1
    let g : List Nat := Id.run do
      let mut x := 271828 + nr + d
      let mut cols : Array Nat := (Array.range (min d nr)).map fun i => 1 <<< i
      for _ in [min d nr:nr] do
        x := lcg x
        cols := cols.push (1 + (x / 65536) % ((1 <<< d) - 1))
      return (List.range d).map fun j =>
        (List.range nr).foldl (fun m i => if (cols.getD i 0).testBit j then m ||| (1 <<< i) else m) 0
    { e := 0, groups := [g] }

/-! ## Information sets -/

/-- `Σ_{i ≤ m} C(d, i)`, capped (an estimate of the work, untrusted). -/
def binomSum (d m : Nat) : Nat := Id.run do
  let mut s := 0
  let mut c := 1
  for i in [0:m + 1] do
    if i > d then break
    s := s + c
    c := c * (d - i) / (i + 1)
    if s > 1000000000000 then return s
  return s

/-- Pairwise disjoint free positions, given the union of the earlier ones. -/
def disjFree : Nat → List KCert → Bool
  | _, [] => true
  | acc, k :: ks => (acc &&& maskOf k.free == 0) && disjFree (acc ||| maskOf k.free) ks

/-- Certificates of one domain with pairwise disjoint free positions. -/
def infoOK (t : SliceTab) (D : Nat) (ks : List KCert) : Bool :=
  !ks.isEmpty && ks.all (chkCertD t D) && disjFree 0 ks

/-- Words of the information-set rule per node, at most. -/
def infoBudget : Nat := 3000000

/-- `infoChain`, tried only if the support of the kernel leaves room for enough information sets
to meet the budget (untrusted heuristic). -/
def infoChainW (t : SliceTab) (vec : Array Nat) (D : Nat) (k1 : KCert) (W : Nat) : List KCert :=
  let d := k1.basis.length
  let n := popN (D &&& orAll k1.basis)
  let mmax := min 8 (n / max d 1)
  if mmax == 0 || decide (infoBudget < mmax * binomSum d (W / mmax)) then [k1]
  else infoChain t vec D k1 mmax

/-- The plan with `g` groups of contiguous met rows of cell `e` (in a spread order), each with a
local selector space of dimension `need / g + 1`. -/
def planEG (c : Ctx11) (W v live e g : Nat) : Plan :=
  let t := c.tab v
  let nr := (t.rowsAt e).size
  let st := spreadStep nr
  let pos := ((List.range nr).map fun u => st * u % nr).filter fun b => rmAt c.rm v e b &&& live != 0
  let n := pos.length
  let dim := coverNeed (t.cwAt e) W / g + 1
  let pa := pos.toArray
  { e := e, groups := (List.range g).map fun gi =>
      let lo := n * gi / g
      let hi := n * (gi + 1) / g
      let lb := ((c.lmb.getD (hi - lo) #[]).getD dim (Thunk.pure [])).get
      lb.map fun u => (List.range (hi - lo)).foldl
        (fun m i => if u.testBit i then m ||| (1 <<< pa.getD (lo + i) 0) else m) 0 }

/-- Estimated cost (seconds) of a domain with a shortened kernel of dimension `d` on `n` live
coordinates. -/
def leafCost (W d n : Nat) : Float :=
  if d ≤ leafDimC then 0.004 + 3.0e-7 * (2 ^ d).toFloat
  else
    let m := min 8 (n / max d 1)
    let words := if m == 0 then 1.0e15 else (m * binomSum d (W / m)).toFloat
    if words ≤ 3.0e6 then 0.004 * (m.toFloat + 1.0) + 3.0e-7 * words
    else 1.0 * Float.pow 2.0 ((d.toFloat - 40.0) / 4.0)
where leafDimC : Nat := 14

/-- A plan chosen by probing a few children of each candidate (cell, number of groups): the
estimated cost is the number of children times the mean `leafCost` of the probed children. -/
def planProbe (c : Ctx11) (W v live : Nat) : Option (Plan × Float) := Id.run do
  let t := c.tab v
  let mut best : Option (Plan × Float) := none
  for e in [0:t.E] do
    if t.cwAt e ≤ 2 then
      let nr := (t.rowsAt e).size
      let n := ((List.range nr).filter fun b => rmAt c.rm v e b &&& live != 0).length
      let need := coverNeed (t.cwAt e) W
      for g in [2, 3, 4, 5, 6, 8, 10, 13, 25] do
        let tt := need / g
        if g ≤ need + 1 && tt + 1 ≤ n / g && tt < 13 then
          let p := planEG c W v live e g
          let nch := (p.groups.map fun gr => 2 ^ gr.length - 1).sum
          let probes := (p.groups.take 2).flatMap fun gr => (List.range (min 2 (2 ^ gr.length - 1))).map
            fun i => xorsel gr (i + 1)
          let costs := probes.map fun sm =>
            let D' := peel t c.rm v (t.nQ + 1) (domSel c.rm v e nr sm live)
            if D' == 0 then 0.001
            else
              let k' := kernD t (c.vecs.getD v #[]) D'
              leafCost W k'.basis.length (popN (D' &&& orAll k'.basis))
          let est := nch.toFloat * (costs.foldl (· + ·) 0.0) / (max 1 costs.length).toFloat
          match best with
          | some (_, b) => if est < b then best := some (p, est)
          | none => best := some (p, est)
  return best

/-- The plan of a cover step (untrusted): probed for large kernels, the solver's heuristic
otherwise. -/
def planFor (c : Ctx11) (W v d live : Nat) : Option Plan :=
  if 36 ≤ d then (planProbe c W v live).map (·.1) else planHeur c W v d live

/-! ## The cover search -/

/-- The largest dimension of a shortened kernel that is walked in full. -/
def leafDim : Nat := 14

/-- Counters of the cover jobs (in the fields of `Stats2`): `nodes` = domains, `locals` = words
weighed, `leaves` = words in the stabilizer span, `rejWt` = top-level combinations, `rejMis` =
nonzero shortened kernels, `rejNeed` = cover steps, `rejMaj` = full walks of a large kernel. -/
def cntTop (s : Stats2) : Stats2 := { s with rejWt := s.rejWt + 1 }
def cntKer (s : Stats2) : Stats2 := { s with rejMis := s.rejMis + 1 }
def cntStep (s : Stats2) : Stats2 := { s with rejNeed := s.rejNeed + 1 }
def cntWalk (s : Stats2) : Stats2 := { s with rejMaj := s.rejMaj + 1 }
def cntInfo (s : Stats2) : Stats2 := { s with rejMaj := s.rejMaj + 1000000 }

/-- `acc` plus the bits of `w`, counted 48 at a time, exceeds `W` (found as soon as it is
seen; never `true` wrongly). -/
def popGt : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, w, acc, W =>
    if w = 0 then false
    else
      let a := acc + pop48 (w % 281474976710656)
      if W < a then true else popGt f (w >>> 48) a W

/-- A word of the shortened kernel: weighed, and if it is light, tested against the span in
every slice of the class of `v`. -/
def leafW (c : Ctx11) (W v w : Nat) (st : Stats2) : Stats2 :=
  let st := st.tick
  if w == 0 || popGt 64 w 0 W then st
  else (c.clsOf v).foldl (fun st u => pureLeaf c.c2 W u w st) st

/-- Every word of weight `≤ W` of the shortened kernel on the domain `D` that is a kernel word
of slice `v` reaches `leafW`. -/
def exhaust (c : Ctx11) (W v : Nat) : Nat → Nat → Stats2 → Stats2
  | 0, _, st => st.fail
  | fuel + 1, D, st =>
    let t := c.tab v
    let D1 := peel t c.rm v (t.nQ + 1) D
    if D1 = 0 then st.node
    else
      let k := kernD t (c.vecs.getD v #[]) D1
      if !chkCertD t D1 k then st.fail
      else if k.basis.isEmpty then st.node
      else if k.basis.length ≤ leafDim then
        kenumB (leafW c W v) k.basis W 0 (cntKer st.node)
      else
        let ks := infoChainW t (c.vecs.getD v #[]) D1 k W
        if decide (ks.length * binomSum k.basis.length (W / ks.length) ≤ infoBudget) &&
            infoOK t D1 ks then
          ks.foldl (fun st' kj => kenumB (leafW c W v) kj.basis (W / ks.length) 0 st')
            (cntInfo (cntKer st.node))
        else
        let live := D1 &&& orAll k.basis
        -- (the full walk is written out in both branches: a shared `let` would be evaluated
        -- eagerly by the compiled code)
        match planFor c W v k.basis.length live with
        | none => kenumB (leafW c W v) k.basis W 0 (cntWalk (cntKer st.node))
        | some p =>
          if !planOK t W p then kenumB (leafW c W v) k.basis W 0 (cntWalk (cntKer st.node))
          else
            p.groups.foldl (fun st' g =>
              loopN (fun cc st'' =>
                  exhaust c W v fuel (domSel c.rm v p.e (t.rowsAt p.e).size (xorsel g cc) live) st'')
                1 (2 ^ g.length - 1) st')
              (cntStep (cntKer st.node))

/-- Depth bound of the recursion. -/
def coverFuel : Nat := 40

/-- The columns of cell `e` rotate with the shift of the qubits: the column of `shG M l` is the
column of `l` rotated by one row. -/
def chkRotCol (t : SliceTab) (M e : Nat) : Bool :=
  allR t.nQ fun l =>
    decide (shG M l < t.nQ) && t.c (shG M l) e == rotN (t.rowsAt e).size 1 (t.c l e)

/-- The symmetry of the top-level plan is valid: the shift is a symmetry of the code, the plan
has one group, its masks are closed under rotation by `k` rows, `ord` rotations act as the
identity on combinations, and the columns rotate with the shift. -/
def symOK (c : Ctx11) (v : Nat) (p : Plan) (sy : Sym) : Bool :=
  let t := c.tab v
  let g := p.groups.headD []
  let nr := (t.rowsAt p.e).size
  c.c2.base.shift && p.groups.length == 1 && sy.img.length == g.length && decide (0 < sy.ord) &&
    (allR g.length fun i => (sy.img.getD i 0) >>> g.length == 0 &&
      rotIter nr sy.k (g.getD i 0) == xorsel g (sy.img.getD i 0) &&
      iterR sy sy.ord (1 <<< i) == 1 <<< i) &&
    chkRotCol t c.c2.base.M p.e

/-- The symmetry of the top-level group (untrusted; checked by `symOK`): the least `k` dividing
the number of rows such that rotation by `k` rows maps the span of the masks to itself. -/
def topSym (c : Ctx11) (v : Nat) (p : Plan) : Option Sym := Id.run do
  let t := c.tab v
  let g := p.groups.headD []
  let nr := (t.rowsAt p.e).size
  -- pivot table of the masks, with combinations
  let mut pv : Array Nat := Array.replicate (nr + 1) 0
  let mut pc : Array Nat := Array.replicate (nr + 1) 0
  let mut i := 0
  for b in g do
    let mut y := b
    let mut cb := 1 <<< i
    for _ in [0:nr + 1] do
      if y != 0 && pv.getD y.log2 0 != 0 then
        cb := cb ^^^ pc.getD y.log2 0
        y := y ^^^ pv.getD y.log2 0
    if y != 0 then
      pv := pv.setIfInBounds y.log2 y
      pc := pc.setIfInBounds y.log2 cb
    i := i + 1
  let coords (y0 : Nat) : Option Nat := Id.run do
    let mut y := y0
    let mut cb := 0
    for _ in [0:nr + 1] do
      if y != 0 && pv.getD y.log2 0 != 0 then
        cb := cb ^^^ pc.getD y.log2 0
        y := y ^^^ pv.getD y.log2 0
    return if y == 0 then some cb else none
  for k in [1:nr + 1] do
    if nr % k == 0 then
      let imgs := g.map fun b => coords (rotN nr k b)
      if imgs.all Option.isSome then
        return some { k := k, img := imgs.map (·.getD 0), ord := nr / k }
  return none

/-- One job of the cover of slice `v`: the top-level combinations `lo ≤ cc < hi` of group `gi`
of the top plan.  With a valid symmetry only the least combination of each orbit is run. -/
def runCover (c : Ctx11) (W v gi lo hi : Nat) (st : Stats2) : Stats2 :=
  let t := c.tab v
  let p := topPlan c W v
  if !planOK t W p then st.fail
  else
    let g := p.groups.getD gi []
    let full := (1 <<< t.nQ) - 1
    let sy := (topSym c v p).getD default
    let useSym := (topSym c v p).isSome && symOK c v p sy
    loopN (fun cc st' =>
        if cc == 0 then st'
        else if useSym && !isNormal sy cc then st'
        else exhaust c W v coverFuel (domSel c.rm v p.e (t.rowsAt p.e).size (xorsel g cc) full)
          (cntTop st'))
      lo (hi - lo) st

/-! ## Jobs -/

inductive Job11 where
  | mixed (j : Job)
  | pure (v j : Nat)
  | cover (v gi lo hi : Nat)

/-- Top-level combinations per cover job. -/
def coverChunk : Nat := 4096

/-- The cover jobs of slice `v`; at least one (a plan without groups fails `planOK` in it). -/
def coverJobs (c : Ctx11) (W v : Nat) : List Job11 :=
  let p := topPlan c W v
  (List.range (max 1 p.groups.length)).flatMap fun gi =>
    let total := 2 ^ (p.groups.getD gi []).length
    (List.range ((total + coverChunk - 1) / coverChunk)).map fun i =>
      Job11.cover v gi (i * coverChunk) (min total ((i + 1) * coverChunk))

def pureJobs11 (c : Ctx11) (W : Nat) : List Job11 :=
  (List.range c.c2.base.NS).flatMap fun v =>
    if c.covAt v then (if c.repAt v == v then coverJobs c W v else [])
    else (List.range (c.c2.kernsAt v).length).map fun j => Job11.pure v j

def jobsOf11 (c : Ctx11) (W : Nat) : List Job11 :=
  (mixedJobs c.c2 W).map Job11.mixed ++ pureJobs11 c W

def jobsArr11 (c : Ctx11) (W : Nat) : Array Job11 := (jobsOf11 c W).toArray

def runJob11 (c : Ctx11) (W : Nat) (job : Job11) (st : Stats2) : Stats2 :=
  match job with
  | .mixed j => runMixed c.c2 W j st
  | .pure v j => runPure c.c2 W v j st
  | .cover v gi lo hi => runCover c W v gi lo hi st

def jobStats11 (c : Ctx11) (W : Nat) (jobs : Array Job11) (j : Nat) : Stats2 :=
  match jobs[j]? with
  | some job => runJob11 c W job {}
  | none => {}

/-! ## Checking the additional tables -/

/-- The row masks are the incidences of the column masks. -/
def chkRm (c : Ctx11) : Bool :=
  allR c.c2.base.NS fun v => allR (c.tab v).E fun e => allR ((c.tab v).rowsAt e).size fun b =>
    rmAt c.rm v e b >>> (c.tab v).nQ == 0 &&
    allR (c.tab v).nQ fun l => (rmAt c.rm v e b).testBit l == ((c.tab v).c l e).testBit b

/-- Two slices have the same tables (the same columns in every cell). -/
def sameTab (t t' : SliceTab) : Bool :=
  t.nQ == t'.nQ && t.E == t'.E && t.col == t'.col &&
    (List.range t.E).all fun e => (t.rowsAt e).size == (t'.rowsAt e).size

/-- Every cover slice has a representative: a cover slice that represents itself and has the
same tables. -/
def chkRep (c : Ctx11) : Bool :=
  allR c.c2.base.NS fun v =>
    !c.covAt v ||
      (decide (c.repAt v < c.c2.base.NS) && c.covAt (c.repAt v) &&
        c.repAt (c.repAt v) == c.repAt v && sameTab (c.tab v) (c.tab (c.repAt v)))

def checkCtx11 (f : CodeFile) (sec : Sec) (c : Ctx11) : Bool :=
  checkCtx2 f sec c.c2 && chkRm c && chkRep c

/-! ## Building the tables (untrusted) -/

/-- A shape `(M, a, b)` is plausible if the first rows each meet one U-slice and one V-slice. -/
def quickShape (f : CodeFile) (sec : Sec) (s : Nat × Nat × Nat) : Bool :=
  let M := s.1
  let a := s.2.1
  let b := s.2.2
  let slOfQ (g : Nat) : Nat :=
    let fb := g / M
    if fb < a * a then
      match sec with
      | .Z => fb % a
      | .X => fb / a
    else
      let r := fb - a * a
      match sec with
      | .Z => a + r / b
      | .X => a + r % b
  ((hRows f sec).take 4).all fun row =>
    let vs := row.map slOfQ
    let us := vs.filter (· < a)
    let ws := vs.filter (a ≤ ·)
    !us.isEmpty && !ws.isEmpty && us.all (· == us.headD 0) && ws.all (· == ws.headD 0)

/-- The tables of generation 1 for the plausible shape with the least `M` that passes `checkCtx`. -/
def mkBase (f : CodeFile) (sec : Sec) : Ctx :=
  let cands := ((shapes f.n).filter (quickShape f sec)).mergeSort (fun x y => x.1 ≤ y.1)
  match cands.find? (fun s => checkCtx f sec (build f sec s.1 s.2.1 s.2.2)) with
  | some s => build f sec s.1 s.2.1 s.2.2
  | none => build f sec 1 1 1

def buildVecs (base : Ctx) : Array (Array Nat) :=
  (Array.range base.NS).map fun v =>
    let t := base.tab v
    (Array.range t.nQ).map fun l =>
      (List.range t.E).foldl (fun s e => s ||| (t.c l e <<< (128 * e))) 0

def buildRm (base : Ctx) : RowMasks :=
  (Array.range base.NS).map fun v =>
    let t := base.tab v
    (Array.range t.E).map fun e =>
      (Array.range (t.rowsAt e).size).map fun b => maskOf (t.incAt e b)

/-- Kernel certificates for all cells of slice `v`: one certificate (the cover slices and the
slices with a small kernel need no more). -/
def buildKern11 (base : Ctx) (vecs : Array (Array Nat)) : Array (List KCert) :=
  (Array.range base.NS).map fun v =>
    let t := base.tab v
    [kernD t (vecs.getD v #[]) ((1 <<< t.nQ) - 1)]

/-- Certificates for the affine shortcut: the sets of cells whose kernel has dimension `≤ 10`. -/
def buildAcert11 (base : Ctx) (vecs : Array (Array Nat)) : Array (Array (Option KCert)) :=
  (Array.range base.NS).map fun v =>
    let t := base.tab v
    let vv := vecs.getD v #[]
    (Array.range (2 ^ t.E)).map fun m =>
      if m = 0 then none
      else
        let cells := (List.range t.E).filter fun e => m.testBit e
        -- columns restricted to the cells of `m`
        let vm : Array Nat := vv.map fun x =>
          cells.foldl (fun s e => s ||| (((x >>> (128 * e)) % (1 <<< 128)) <<< (128 * e))) 0
        let k := kernD t vm ((1 <<< t.nQ) - 1)
        if k.basis.length ≤ 10 then some { k with cells := cells } else none

def mkCtx11 (f : CodeFile) (sec : Sec) : Ctx11 :=
  let base := mkBase f sec
  let vecs := buildVecs base
  let ad := buildAdj base
  let kern := buildKern11 base vecs
  let c2 : Ctx2 :=
    { base := base
      adj := ad.1
      even := ad.2
      srows := (sRows f sec).toArray
      sinc := buildSinc f.n (sRows f sec).toArray
      kern := kern
      acert := buildAcert11 base vecs
      dict := (Array.range base.NS).map fun v =>
        (Array.range (base.tab v).E).map fun e =>
          Thunk.mk fun _ => buildDict (base.tab v) e }
  let cov := kern.map fun ks => decide (40 < ((ks.headD default).basis.length))
  { c2 := c2
    rm := buildRm base
    cov := cov
    rep := (Array.range base.NS).map fun v =>
      match (List.range base.NS).find? (fun u =>
          cov.getD u false && sameTab (base.tab v) (base.tab u)) with
      | some u => u
      | none => v
    vecs := vecs
    lmb := (Array.range 128).map fun len =>
      (Array.range 14).map fun d => Thunk.mk fun _ => if 1 ≤ d && d ≤ len then localBasis len d else [] }

/-! ## Sector exchange by transposition -/

/-- Transposition of both arrays at fixed position: fibre `a i + j ↦ a j + i` of `U`,
`a² + b r + s ↦ a² + b s + r` of `V`. -/
def trQ (M a b g : Nat) : Nat :=
  let f := g / M
  let t := g % M
  if f < a * a then M * (a * (f % a) + f / a) + t
  else if f < a * a + b * b then M * (a * a + b * ((f - a * a) % b) + (f - a * a) / b) + t
  else g

/-- `tr` maps every row of `R` to a row of `R'` (as sets). -/
def mapsRows (tr : Nat → Nat) (R R' : List (List Nat)) : Bool :=
  R.all fun r => R'.any fun r' => sameSet (r.map tr) r'

/-- The exchange test: the transposition (shape from the tables of sector Z) is an involution of
the qubits that maps the rows of `hx` to rows of `hz` and the rows of `hz` to rows of `hx`. -/
def checkExch11 (f : CodeFile) : Bool :=
  let base := mkBase f .Z
  let tr := trQ base.M (base.tab 0).F (base.NS - (base.tab 0).F)
  allR f.n (fun g => decide (tr g < f.n) && tr (tr g) == g) &&
    mapsRows tr f.hx f.hz && mapsRows tr f.hz f.hx

/-! ## The functions of the soundness theorem -/

def checkInput11 (f : CodeFile) : Bool :=
  checkCtx11 f .Z (mkCtx11 f .Z) && checkCtx11 f .X (mkCtx11 f .X) && commOK f

def numJobs11 (f : CodeFile) (W : Nat) (sec : Sec) : Nat := (jobsArr11 (mkCtx11 f sec) W).size

def checkJob11 (f : CodeFile) (W : Nat) (sec : Sec) (j : Nat) : Bool :=
  (jobStats11 (mkCtx11 f sec) W (jobsArr11 (mkCtx11 f sec) W) j).bad == 0

end QEDVerify.Check11
