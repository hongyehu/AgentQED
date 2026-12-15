/-
Verified checker for the affine-flat cover search (code21): definitions.

Everything the executable `check21` runs is defined here.  This file imports Lean core, `Std` and
`Check29Def` (itself core only), never Mathlib, so that it compiles to native code.  The soundness
theorem `QEDVerify.Check21.check21_sound` (file `Check21Sound.lean`) is about these very
definitions.  The rules are those of the code21 section of `verification/rules/BY_CODE.md`.

## The search, for one sector (checks `R`, stabilizers `S`; sector Z: `R = hx`)

* **Primary rows.**  `P = |R| / 4`; the rows `R[0] … R[P-1]` must partition the qubits
  (`rowOf`, tested by `primOK`).  A word with zero syndrome meets every primary row evenly, so its
  support splits into *events* (pairs inside a primary row).
* **Labels and characters.**  Row `t < P` gets the label `lam[t] = x^t` in
  `F₂[x]/(x¹¹+x⁷+x⁶+x+1)` (11 bits).  For a functional `a < 2048` the *character* `chr a` has bit
  `t` equal to the parity of `a &&& lam[t]` (`mkChars`).
* **Evaluation-code lemma** (C21-R7, `Code21.evaluation_code_lemma`; used as `flat_shape` for at
  most 14 events, i.e. `W ≤ 28`): two affine functions with independent gradients such that the
  events outside `{f₁ = f₂ = 0}` number `J ≤ 1`, or `J = 2` in rows of one value, or `J = 3` in
  three rows of three different values.
* **Planes modulo the shift.**  The shift (tested by `shiftOK`: a permutation of the qubits mapping
  rows of `R` onto rows of `R`, rows of `S` onto rows of `S`, primary row `t` onto row `t + 1 mod P`)
  rotates the rows.  `planes` (built like the solver's `flats.py`; not trusted) is tested by
  `planesOK`: for every pair `a₁ < a₂` of nonzero functionals a stored plane `(ap, bp)` and a
  rotation `j` make the rotated characters of `a₁`, `a₂` two different elements of
  `{chr ap, chr bp, chr ap ⊕ chr bp}`; then the rotated zero set of `(f₁, f₂)` is the set of rows
  of one *colour* `d < 4` of the stored plane.  A flat index is (plane, colour): its rows of that
  colour are the *main rows*, the others the *outside rows*.
* **Jobs.**  Job `3 (4 plane + d) + part`: part 0 (`J ≤ 1`), part 1 (`J = 2`), part 2 (`J = 3`).
  `cov` gives blocks of main rows covering every set of at most `t` main rows, `t = W/2`, `W/2 − 2`,
  `W/2 − 3` (any choices are valid; they come from a dynamic programme like the solver's
  `covers.py`, not trusted).
* **One block.**  Block qubit number `i` gives the row `2^i + scol[qs[i]] · 2^L` (`scol` = syndrome
  columns, tested by `scolOK`); one echelon elimination (`St.add` of `Check29Def`).  Every outside
  qubit `u` gets the full reduction `r u` of `scol[u] · 2^L` (all pivot bits removed, `fullRed2`),
  a linear 60-bit signature of its syndrome residue and its block part.  If a logical `v` consists
  of block qubits and events `e₁ … e_J`, the signatures of the events XOR to zero, and the block
  part of `v` lies in `(⊕ block parts of the eᵢ) ⊕ ⟨outputs⟩`.  The joins (`j1`: signature 0; `j2`:
  equal signatures and colours, by buckets; `j3`: for pairs of two colours, the bucket of the third
  colour) reach the true tuple; each candidate is searched by `dfsS` (frozen-coordinate bound,
  limit `W − 2J`), and a word it reaches must be a sum of stabilizer rows (`inSpan`).

Nothing about the code is assumed: `checkInput` tests every fact the proof uses.
-/
import QEDVerify.Check29Def
import Std.Data.HashMap

namespace QEDVerify.Check21

open QEDVerify.Check29

/-! ## Loops (structural recursion, so that the proofs can follow them) -/

/-- `acc + f (k-1) + … + f 0`. -/
def sumUp (f : Nat → Stats) : Nat → Stats → Stats
  | 0, acc => acc
  | k + 1, acc => sumUp f k (acc + f k)

/-- `sumUp` over a list. -/
def sumList {α : Type} (f : α → Stats) : List α → Stats → Stats
  | [], acc => acc
  | x :: xs, acc => sumList f xs (acc + f x)

/-! ## Labels and characters -/

/-- Multiplication by `x` in `F₂[x]/(x¹¹ + x⁷ + x⁶ + x + 1)`. -/
def mulx (v : Nat) : Nat :=
  let y := v <<< 1
  if y >>> 11 == 0 then y else y ^^^ 2243

/-- `lam[t] = x^t`, `t < P`. -/
def lamOf (P : Nat) : Array Nat := Id.run do
  let mut a := #[]
  let mut v := 1
  for _ in [0:P] do
    a := a.push v
    v := mulx v
  return a

/-- Parity of the lowest 11 bits. -/
def par11 (x : Nat) : Bool := (List.range 11).foldl (fun acc i => acc ^^ x.testBit i) false

/-- The character of the functional `a`: bit `t` is the parity of `a &&& lam[t]`. -/
def chrOf (lam : Array Nat) (a : Nat) : Nat :=
  (List.range lam.size).foldl (fun acc t => if par11 (a &&& lam.getD t 0) then acc ||| (1 <<< t) else acc) 0

/-- The characters of all functionals `a < 2048`. -/
def mkChars (lam : Array Nat) : Array Nat := Array.ofFn (n := 2048) fun a => chrOf lam a.val

/-- Rotation of a `P`-bit word: bit `t` of the result is bit `(t + j) % P` of `x` (for `j < P`,
`x < 2^P`). -/
def rotR (P j x : Nat) : Nat := (x >>> j) ||| ((x <<< (P - j)) &&& (2 ^ P - 1))

/-- Rotation the other way by one place (used only to build the plane list). -/
def rotL1 (P x : Nat) : Nat := ((x <<< 1) &&& (2 ^ P - 1)) ||| (x >>> (P - 1))

/-- The two smallest of `x, y, x ⊕ y`. -/
def key2 (x y : Nat) : Nat × Nat :=
  let z := x ^^^ y
  let lo := min x (min y z)
  (lo, if lo == x then min y z else if lo == y then min x z else min x y)

/-! ## Planes modulo the shift (built like `flats.py`; not trusted) -/

/-- The stored planes, and for every key `key2 a b` of a plane the stored plane and the rotation
that brings it there. -/
def genPlanes (P : Nat) (chars : Array Nat) : Array (Nat × Nat) × Std.HashMap (Nat × Nat) (Nat × Nat) :=
  Id.run do
  let mut idx : Std.HashMap Nat Nat := {}
  for a in [0:2048] do
    idx := idx.insert (chars.getD a 0) a
  let nxt : Array Nat := Array.ofFn (n := 2048) fun a => idx.getD (rotL1 P (chars.getD a.val 0)) 0
  let mut seen : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  let mut planes : Array (Nat × Nat) := #[]
  for a in [1:2048] do
    for b in [a+1:2048] do
      if (a ^^^ b) < b then continue
      if seen.contains (a, b) then continue
      let p := planes.size
      planes := planes.push (a, b)
      let mut x := a
      let mut y := b
      for j in [0:P] do
        let k := key2 x y
        if !seen.contains k then
          seen := seen.insert k (p, j)
        x := nxt.getD x 0
        y := nxt.getD y 0
  return (planes, seen)

/-- The test of one pair of functionals against stored plane `p` and rotation `j`. -/
def okPair (P : Nat) (chars : Array Nat) (planes : Array (Nat × Nat)) (a1 a2 p j : Nat) : Bool :=
  let pl := planes.getD p (0, 0)
  let w1 := chars.getD pl.1 0
  let w2 := chars.getD pl.2 0
  let w3 := w1 ^^^ w2
  let x := rotR P j (chars.getD a1 0)
  let y := rotR P j (chars.getD a2 0)
  decide (j < P) && (x == w1 || x == w2 || x == w3) && (y == w1 || y == w2 || y == w3) && x != y

/-! ## Covers of the main rows

`cov` returns blocks (lists) such that every set of at most `t` elements of `xs` lies in one of
them, whatever the choices are (`cov_sound` in `Check21Cover`).  The choices only decide how many
blocks there are and how large they get. -/

/-- How to cover `n` elements with blocks for subsets of size `t`, block budget `b`.
`split a segs`: the first `a` elements and the rest; `segs` lists `(hi, b₁)` for consecutive
ranges `lo … hi` of the number `s` of chosen elements among the first `a`. -/
inductive Choice where
  | whole
  | split (a : Nat) (segs : List (Nat × Nat))
  | groups (g : Nat)

instance : Inhabited Choice := ⟨.whole⟩

/-- The ranges `(lo, hi, b₁)` of a split, from `lo` to `top`; whatever `segs` says, they cover
`lo … top` (the last range is completed if `segs` stops short). -/
def mkSegs (top b : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat × Nat)
  | lo, [] => if lo ≤ top then [(lo, top, b)] else []
  | lo, (hi, b1) :: rest =>
    if lo ≤ top then
      let hi' := max lo (min hi top)
      (lo, hi', b1) :: mkSegs top b (hi' + 1) rest
    else []

/-- The elements of group `i` (groups of `g` consecutive elements). -/
def grp (g : Nat) (xs : List Nat) (i : Nat) : List Nat := (xs.drop (g * i)).take g

def cov (ch : Nat → Nat → Nat → Choice) : Nat → List Nat → Nat → Nat → List (List Nat)
  | 0, xs, _, _ => [xs]
  | fuel + 1, xs, t, b =>
    if xs.length ≤ b then [xs]
    else if t == 0 then [[]]
    else
      match ch xs.length t b with
      | .whole => [xs]
      | .split a segs =>
        if 0 < a ∧ a < xs.length then
          (mkSegs (min t a) b 0 segs).flatMap fun sg =>
            (cov ch fuel (xs.take a) sg.2.1 sg.2.2).flatMap fun A =>
              (cov ch fuel (xs.drop a) (t - sg.1) (b - sg.2.2)).map fun B => A ++ B
        else [xs]
      | .groups g =>
        let ng := (xs.length + g - 1) / g
        if 2 ≤ g ∧ ng < xs.length then
          (cov ch fuel (List.range ng) t (b / g)).map fun β => β.flatMap (grp g xs)
        else [xs]

/-! ### Choices by dynamic programming (not trusted) -/

def INF : Nat := 1000000000000000000

/-- Tables for `n ≤ N`, `t ≤ T`, `b ≤ B`: number of blocks and choice. -/
structure CovTab where
  N : Nat
  T : Nat
  B : Nat
  cnt : Array Nat
  ch : Array Choice

def CovTab.idx (c : CovTab) (n t b : Nat) : Nat := (n * (c.T + 1) + t) * (c.B + 1) + b

def CovTab.count (c : CovTab) (n t b : Nat) : Nat :=
  if n ≤ b then 1 else if t == 0 then 1 else if t > c.T || b > c.B then INF
  else c.cnt.getD (c.idx n (min t n) b) INF

def CovTab.choice (c : CovTab) (n t b : Nat) : Choice :=
  if n ≤ c.N && t ≤ c.T && b ≤ c.B then c.ch.getD (c.idx n (min t n) b) .whole else .whole

/-- The construction of `covers.py` (splits with ranges, groups), by dynamic programming. -/
def mkCovTab (N T B : Nat) : CovTab := Id.run do
  let size := (N + 1) * (T + 1) * (B + 1)
  let mut tab : CovTab := { N := N, T := T, B := B, cnt := Array.replicate size INF,
                            ch := Array.replicate size .whole }
  for n in [1:N+1] do
    for t0 in [0:T+1] do
      let t := min t0 n
      for b in [0:B+1] do
        if n ≤ b || t == 0 then
          tab := { tab with cnt := tab.cnt.setIfInBounds (tab.idx n t0 b) 1 }
          continue
        if b < t then continue
        let mut best := INF
        let mut bestCh : Choice := .whole
        for g in [2:5] do
          let ng := (n + g - 1) / g
          if ng < n && b / g ≥ 1 then
            let c := tab.count ng t (b / g)
            if c < best then
              best := c
              bestCh := .groups g
        for a in [1:n / 2 + 1] do
          let nb := n - a
          let top := min t a
          -- dp[l] for l = top+1 … 0: least cost of the ranges l … top, and the choice
          let mut dp : Array Nat := Array.replicate (top + 2) INF
          let mut dh : Array (Nat × Nat) := Array.replicate (top + 2) (0, 0)
          dp := dp.setIfInBounds (top + 1) 0
          for i in [0:top + 1] do
            let l := top - i
            let mut v := INF
            let mut vc : Nat × Nat := (top, 0)
            for h in [l:top + 1] do
              let rest := dp.getD (h + 1) INF
              if rest ≥ INF then continue
              for b1 in [0:b + 1] do
                let c1 := tab.count a h b1
                if c1 ≥ INF then continue
                let c2 := tab.count nb (t - l) (b - b1)
                if c2 ≥ INF then continue
                if c1 * c2 + rest < v then
                  v := c1 * c2 + rest
                  vc := (h, b1)
            dp := dp.setIfInBounds l v
            dh := dh.setIfInBounds l vc
          let tot := dp.getD 0 INF
          if tot < best then
            -- read the ranges off
            let mut segs : List (Nat × Nat) := []
            let mut l := 0
            for _ in [0:top + 1] do
              if l > top then break
              let hc := dh.getD l (top, 0)
              segs := segs ++ [hc]
              l := hc.1 + 1
            best := tot
            bestCh := .split a segs
        tab := { tab with cnt := tab.cnt.setIfInBounds (tab.idx n t0 b) best,
                          ch := tab.ch.setIfInBounds (tab.idx n t0 b) bestCh }
  return tab

/-! ## One block

Rows of the elimination: block qubit number `i` (the `i`-th qubit of the block's rows) gives
`2^i + (syndrome column of the qubit) · 2^L`, `L` the number of block qubits; outside qubit `u`
gives `scol[u] · 2^L`.  The elimination is `St.add L` of `Check29Def`; its outputs (below `2^L`)
span the zero-syndrome words of the block, as masks over the block qubits. -/

/-- Full reduction: remove every pivot bit; bits without pivot are moved to `acc`.  `none` if the
fuel runs out (then the block is reported as failed). -/
def fullRed2 (L : Nat) (piv : Array Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, x, acc =>
    if x >>> L == 0 then some (x ^^^ acc)
    else
      let j := x.log2 - L
      let p := piv.getD j 0
      if p != 0 then fullRed2 L piv fuel (x ^^^ p) acc
      else fullRed2 L piv fuel (x ^^^ (1 <<< (L + j))) (acc ^^^ (1 <<< (L + j)))

/-- Rotation of a 60-bit word by 7 places (linear). -/
def rot7 (x : Nat) : Nat :=
  ((x <<< 7) &&& 1152921504606846975) ||| ((x &&& 1152921504606846975) >>> 53)

/-- The 60-bit pieces, each rotated by 7 more places than the one below, XORed (linear). -/
def fold60 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, y => (y &&& 1152921504606846975) ^^^ rot7 (fold60 k (y >>> 60))

/-- All pairs `(xs[a], xs[b])`, `a < b`. -/
def pairsOf : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsOf xs

def disj2 (e e' : Nat × Nat) : Bool :=
  e.1 != e'.1 && e.1 != e'.2 && e.2 != e'.1 && e.2 != e'.2

/-- The qubits of a mask over the block qubits `qs`, as a mask over all qubits. -/
def globOf (qs : List Nat) (x : Chunks) : Nat :=
  (List.range qs.length).foldl
    (fun acc i => if cbit x i then acc ^^^ (1 <<< qs.getD i 0) else acc) 0

/-- Depth-first search of `x ⊕ ⟨rows of the chain⟩`, cut by the frozen-coordinate bound (C21-R12):
result `0` iff it reached a word of at most `W` bits for which `leafOK` fails; otherwise `acc` +
the number of nodes. -/
def dfsS (W nw : Nat) (leafOK : Chunks → Bool) : Chain → Chunks → Nat → Nat
  | [], x, acc => if W < cwtAndNot x #[] nw then acc + 1 else if leafOK x then acc + 1 else 0
  | (s, u) :: rest, x, acc =>
    if W < cwtAndNot x u nw then acc + 1
    else
      match dfsS W nw leafOK rest x (acc + 1) with
      | 0 => 0
      | r + 1 => dfsS W nw leafOK rest (cxor nw x s) (r + 1)

/-- Number of buckets. -/
def HB : Nat := 16383

/-- The bucket of a signature. -/
def bkey (s : Nat) : Nat := s % 16381

/-- Buckets: event `i` is in bucket `bkey es[i]`. -/
def mkBuckets (es : Array Nat) : Nat → Array (List Nat) → Array (List Nat)
  | 0, bk => bk
  | i + 1, bk =>
    let k := bkey (es.getD i 0)
    mkBuckets es i (bk.setIfInBounds k (i :: bk.getD k []))

/-- Buckets of the events of a list. -/
def mkBucketsL (es : Array Nat) : List Nat → Array (List Nat) → Array (List Nat)
  | [], bk => bk
  | i :: l, bk =>
    let k := bkey (es.getD i 0)
    mkBucketsL es l (bk.setIfInBounds k (i :: bk.getD k []))

/-- Everything a block needs. -/
structure Blk where
  W : Nat
  /-- block qubits -/
  qs : List Nat
  /-- chunks of a block mask -/
  nwB : Nat
  /-- echelon basis of the stabilizer rows -/
  spiv : Array Nat
  /-- chain of the coset search (outputs of the elimination) -/
  ch : Chain
  /-- events, their colour, their block part, their signature -/
  ev : Array (Nat × Nat)
  ec : Array Nat
  xe : Array Chunks
  es : Array Nat
  bk : Array (List Nat)
  /-- the syndrome residues of the events (exact, unlike the signatures) -/
  er : Array Nat

/-- The mask of the qubits of a list of events. -/
def evsMask : List (Nat × Nat) → Nat
  | [] => 0
  | e :: es => (1 <<< e.1) ^^^ (1 <<< e.2) ^^^ evsMask es

/-- The test of one candidate: `x` the block part, `evs` the outside events (`J` of them). -/
def Blk.cand (c : Blk) (J : Nat) (x : Chunks) (evs : List (Nat × Nat)) : Stats :=
  match dfsS (c.W - 2 * J) c.nwB (fun y => inSpan c.spiv (globOf c.qs y ^^^ evsMask evs)) c.ch x 0 with
  | 0 => { bad := 1, edges := 1 }
  | r + 1 => { edges := 1, qnodes := r + 1 }

/-- `cwtAndNot (a ⊕ b ⊕ c) u` without building `a ⊕ b ⊕ c`. -/
def cwt3 (a b c u : Chunks) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let x := a.getD k 0 ^^^ b.getD k 0 ^^^ c.getD k 0
    cwt3 a b c u k + pop60 (x ^^^ (x &&& u.getD k 0))

/-- The XOR of the syndrome residues of up to three events. -/
def Blk.res3 (c : Blk) (J : Nat) (is : List Nat) : Nat :=
  c.er.getD (is.getD 0 0) 0 ^^^ (if J ≥ 2 then c.er.getD (is.getD 1 0) 0 else 0) ^^^
    (if J ≥ 3 then c.er.getD (is.getD 2 0) 0 else 0)

/-- A candidate given by up to three events: skipped when its frozen part is already too heavy
(this is the first test of `dfsS`), or when the syndrome residues of the events do not cancel (the
signatures only filter; a collision of signatures must not reach the coset search, whose words must
then have zero syndrome). -/
def Blk.cand3 (c : Blk) (J : Nat) (is : List Nat) : Stats :=
  let x1 := c.xe.getD (is.getD 0 0) #[]
  let x2 := if J ≥ 2 then c.xe.getD (is.getD 1 0) #[] else #[]
  let x3 := if J ≥ 3 then c.xe.getD (is.getD 2 0) #[] else #[]
  if c.W - 2 * J < cwt3 x1 x2 x3 (topU c.ch) c.nwB then {}
  else if c.res3 J is != 0 then {}
  else c.cand J (cxor c.nwB (cxor c.nwB x1 x2) x3) (is.map fun i => c.ev.getD i (0, 0))

/-- `J = 1`: events with signature zero. -/
def Blk.j1 (c : Blk) : Stats :=
  sumUp (fun i => if c.es.getD i 0 == 0 then c.cand3 1 [i] else {}) c.ev.size {}

/-- `J = 2`: for every event `i₂`, the earlier events of its bucket with the same signature and
the same colour. -/
def Blk.j2 (c : Blk) : Stats :=
  sumUp (fun i2 =>
    let s := c.es.getD i2 0
    let col := c.ec.getD i2 0
    sumList (fun i1 =>
      if decide (i1 < i2) && c.es.getD i1 0 == s && c.ec.getD i1 0 == col &&
          disj2 (c.ev.getD i1 (0,0)) (c.ev.getD i2 (0,0))
      then c.cand3 2 [i1, i2] else {})
      (c.bk.getD (bkey s) []) {}) c.ev.size {}

/-- `J = 3`, inner loop: for event `i₂` of the list, the events in the bucket of the XOR of the
signatures (the buckets hold the events of the third colour only). -/
def Blk.j3in (c : Blk) (s1 i1 : Nat) : List Nat → Stats → Stats
  | [], acc => acc
  | i2 :: rest, acc =>
    let s := s1 ^^^ c.es.getD i2 0
    let acc' := match c.bk.getD (bkey s) [] with
      | [] => acc
      | l => sumList (fun i3 => if c.es.getD i3 0 == s then c.cand3 3 [i1, i2, i3] else {}) l acc
    c.j3in s1 i1 rest acc'

/-- `J = 3`: for every pair from the lists `la`, `lb` (two of the three outside colours), the
events of the third colour with the XOR signature. -/
def Blk.j3 (c : Blk) (la lb : List Nat) : Stats :=
  sumList (fun i1 => c.j3in (c.es.getD i1 0) i1 lb {}) la {}

/-! ## Input tables -/

/-- Everything the jobs need. -/
structure Prep where
  n : Nat
  P : Nat
  R : List (List Nat)
  S : List (List Nat)
  Ra : Array (List Nat)
  /-- syndrome columns: bit `i` of `scol[q]` iff `q ∈ R[i]` -/
  scol : Array Nat
  /-- echelon basis of the stabilizer rows -/
  spiv : Array Nat
  lam : Array Nat
  chars : Array Nat
  planes : Array (Nat × Nat)
  finder : Std.HashMap (Nat × Nat) (Nat × Nat)
  rowOf : Array Nat
  sh : Array Nat
  shInv : Array Nat
  rsucc : Array Nat
  ssucc : Array Nat

/-- The image of a row under the shift, as a sorted list (for lookups only). -/
def imgKey (sh : Array Nat) (r : List Nat) : List Nat := (r.map fun q => sh.getD q 0).mergeSort

/-- For every row, the index of the row that is its image under the shift (not trusted). -/
def succIdx (sh : Array Nat) (rows : List (List Nat)) : Array Nat := Id.run do
  let mut m : Std.HashMap (List Nat) Nat := {}
  let mut i := 0
  for r in rows do
    m := m.insert r.mergeSort i
    i := i + 1
  return (rows.map fun r => m.getD (imgKey sh r) 0).toArray

def mkPrep (f : CodeFile) (sec : Sec) : Prep :=
  let n := f.n
  let R := hRows f sec
  let S := sRows f sec
  let Ra := R.toArray
  let P := R.length / 4
  let lam := lamOf P
  let chars := mkChars lam
  let gp := genPlanes P chars
  let rowOf : Array Nat := Id.run do
    let mut a := Array.replicate n P
    for t in [0:P] do
      for q in Ra.getD t [] do
        a := a.setIfInBounds q t
    return a
  let sh : Array Nat := Array.ofFn (n := n) fun q => if P == 0 then q.val else
    P * (q.val / P) + (q.val % P + 1) % P
  let shInv : Array Nat := Array.ofFn (n := n) fun q => if P == 0 then q.val else
    P * (q.val / P) + (q.val % P + P - 1) % P
  { n := n, P := P, R := R, S := S, Ra := Ra, scol := columns n R, spiv := stabPiv n S,
    lam := lam, chars := chars, planes := gp.1, finder := gp.2, rowOf := rowOf, sh := sh,
    shInv := shInv, rsucc := succIdx sh R, ssucc := succIdx sh S }

/-! ## Input tests -/

/-- The syndrome columns are right. -/
def scolOK (p : Prep) : Bool :=
  allR p.n fun q => low p.R.length (p.scol.getD q 0) &&
    allR p.R.length fun i => (p.scol.getD q 0).testBit i == (rowAt p.R i).contains q

/-- The primary rows partition the qubits, and `rowOf` names the primary row of every qubit. -/
def primOK (p : Prep) : Bool :=
  decide (0 < p.P) && decide (p.P ≤ p.R.length) &&
  (allR p.P fun t => (rowAt p.R t).all fun q => p.rowOf.getD q 0 == t) &&
  (allR p.n fun q => decide (p.rowOf.getD q 0 < p.P) && (rowAt p.R (p.rowOf.getD q 0)).contains q)

/-- `sh` is a permutation of the qubits with inverse `shInv`. -/
def permOK (p : Prep) : Bool :=
  allR p.n fun q => decide (p.sh.getD q 0 < p.n) && decide (p.shInv.getD q 0 < p.n) &&
    p.shInv.getD (p.sh.getD q 0) 0 == q && p.sh.getD (p.shInv.getD q 0) 0 == q

/-- Row `i` is mapped by the shift onto row `succ[i]`; every row is the image of a row. -/
def rowsMapOK (sh shInv : Array Nat) (rows : List (List Nat)) (succ : Array Nat) : Bool :=
  (allR rows.length fun i =>
    decide (succ.getD i 0 < rows.length) &&
    ((rowAt rows i).all fun q => (rowAt rows (succ.getD i 0)).contains (sh.getD q 0)) &&
    ((rowAt rows (succ.getD i 0)).all fun q => (rowAt rows i).contains (shInv.getD q 0))) &&
  (allR rows.length fun i => (List.range rows.length).any fun k => succ.getD k 0 == i)

/-- The shift is a symmetry of both row families and rotates the primary rows. -/
def shiftOK (p : Prep) : Bool :=
  permOK p && rowsMapOK p.sh p.shInv p.R p.rsucc && rowsMapOK p.sh p.shInv p.S p.ssucc &&
    allR p.P fun t => p.rsucc.getD t 0 == (t + 1) % p.P

/-- The labels are `P` different numbers below `2^11`. -/
def lamOK (p : Prep) : Bool :=
  p.lam.size == p.P &&
  (allR p.P fun t => decide (p.lam.getD t 0 < 2048) &&
    allR t fun s => p.lam.getD s 0 != p.lam.getD t 0)

/-- Every pair of nonzero functionals `a₁ < a₂` is matched by a stored plane and a rotation. -/
def planesOK (p : Prep) : Bool :=
  allR 2048 fun a1 => a1 == 0 || allR 2048 fun a2 => !decide (a1 < a2) ||
    match p.finder.get? (key2 a1 a2) with
    | some (pl, j) => okPair p.P p.chars p.planes a1 a2 pl j
    | none => false

def checkInputP (p : Prep) (f : CodeFile) : Bool :=
  commOK f && scolOK p && primOK p && shiftOK p && lamOK p && planesOK p

/-- The input test of a sector. -/
def checkInput (f : CodeFile) (sec : Sec) : Bool := checkInputP (mkPrep f sec) f

/-! ## Jobs -/

/-- Block budgets of the parts (heuristic; not used by the proof).  Blocks of more than about 22
rows have an image that fills nearly all of the syndrome space, so that most pairs of events
match; part 0 has no pairs. -/
def budgetOf (part : Nat) : Nat := if part == 0 then 24 else 22

structure Ctx where
  prep : Prep
  W : Nat
  tab : CovTab

def mkCtx (f : CodeFile) (W : Nat) (sec : Sec) : Ctx :=
  let p := mkPrep f sec
  { prep := p, W := W, tab := mkCovTab 36 (W / 2) 24 }

/-- Colour of row `t` for the characters `w₁`, `w₂`. -/
def colorOf (w1 w2 t : Nat) : Nat := (if w1.testBit t then 1 else 0) + (if w2.testBit t then 2 else 0)

def Ctx.planeChars (c : Ctx) (pl : Nat) : Nat × Nat :=
  let pp := c.prep.planes.getD pl (0, 0)
  (c.prep.chars.getD pp.1 0, c.prep.chars.getD pp.2 0)

def Ctx.mainRows (c : Ctx) (pl d : Nat) : List Nat :=
  let w := c.planeChars pl
  (List.range c.prep.P).filter fun t => colorOf w.1 w.2 t == d

/-- The cover size `t` of a part: `W/2` (part 0: `J ≤ 1`), `W/2 − 2` (part 1: `J = 2`),
`W/2 − 3` (part 2: `J = 3`). -/
def tOf (W part : Nat) : Nat := if part == 0 then W / 2 else if part == 1 then W / 2 - 2 else W / 2 - 3

/-- The blocks of a job. -/
def Ctx.blocks (c : Ctx) (pl d part : Nat) : List (List Nat) :=
  let M := c.mainRows pl d
  if (part == 1 && c.W / 2 < 2) || (part == 2 && c.W / 2 < 3) then []
  else cov (fun n t b => c.tab.choice n t b) (M.length + 1) M (tOf c.W part) (budgetOf part)

/-- The events of a job: all pairs of qubits of an outside row, with the colour of the row. -/
def Ctx.events (c : Ctx) (pl d : Nat) : Array (Nat × Nat) × Array Nat :=
  let w := c.planeChars pl
  let rows := (List.range c.prep.P).filter fun t => colorOf w.1 w.2 t != d
  let evs := rows.flatMap fun t => (pairsOf (rowAt c.prep.R t)).map fun e => (e, colorOf w.1 w.2 t)
  (evs.toArray.map Prod.fst, evs.toArray.map Prod.snd)

/-- The event lists of the three outside colours (colour `≠ d`), the longest last (it is the one
put into buckets). -/
def colLists (d : Nat) (ec : Array Nat) : List Nat × List Nat × List Nat :=
  let cols := (List.range 4).filter (· != d)
  let byCol := fun col => (List.range ec.size).filter fun i => ec.getD i 0 == col
  let l0 := byCol (cols.getD 0 0)
  let l1 := byCol (cols.getD 1 0)
  let l2 := byCol (cols.getD 2 0)
  if l1.length ≤ l0.length && l2.length ≤ l0.length then (l1, l2, l0)
  else if l2.length ≤ l1.length then (l0, l2, l1)
  else (l0, l1, l2)

/-- The qubits of the block's rows. -/
def blkQs (p : Prep) (B : List Nat) : List Nat := B.flatMap (rowAt p.R)

/-- The elimination of the block: block qubit number `i` gives `2^i + scol[qs[i]] · 2^L`. -/
def blkSt (p : Prep) (qs : List Nat) : St :=
  ((List.range qs.length).map fun i => (1 <<< i) ^^^ (p.scol.getD (qs.getD i 0) 0 <<< qs.length)).foldl
    (St.add qs.length) (St.init p.R.length)

/-- The full reductions of the outside qubits. -/
def blkRq (p : Prep) (qs : List Nat) (st : St) (out : Nat → Bool) : Array (Option Nat) :=
  Array.ofFn (n := p.n) fun q =>
    if out q.val then fullRed2 qs.length st.piv (2 * p.R.length + 4) (p.scol.getD q.val 0 <<< qs.length) 0
    else some 0

/-- The reduced row of a qubit. -/
def rqOf (rq : Array (Option Nat)) (q : Nat) : Nat := (rq.getD q none).getD 0

/-- The signatures of the events. -/
def blkEs (p : Prep) (qs : List Nat) (rq : Array (Option Nat)) (out : Nat → Bool)
    (ev : Array (Nat × Nat)) : Array Nat :=
  let sq : Array Nat := Array.ofFn (n := p.n) fun q =>
    if out q.val then fold60 (p.R.length / 60 + 1) (rqOf rq q.val >>> qs.length) else 0
  ev.map fun e => sq.getD e.1 0 ^^^ sq.getD e.2 0

/-- The syndrome residues of the events. -/
def blkEr (qs : List Nat) (rq : Array (Option Nat)) (ev : Array (Nat × Nat)) : Array Nat :=
  ev.map fun e => (rqOf rq e.1 >>> qs.length) ^^^ (rqOf rq e.2 >>> qs.length)

/-- The block parts of the events. -/
def blkXe (p : Prep) (qs : List Nat) (rq : Array (Option Nat)) (out : Nat → Bool)
    (ev : Array (Nat × Nat)) : Array Chunks :=
  let nwB := qs.length / 60 + 1
  let xq : Array Chunks := Array.ofFn (n := p.n) fun q =>
    if out q.val then toChunks nwB (lowBits qs.length (rqOf rq q.val)) else #[]
  ev.map fun e => cxor nwB (xq.getD e.1 #[]) (xq.getD e.2 #[])

def blkOf (c : Ctx) (qs : List Nat) (st : St) (ev : Array (Nat × Nat)) (ec es : Array Nat)
    (xe : Array Chunks) (er : Array Nat) (bk : Array (List Nat)) : Blk :=
  { W := c.W, qs := qs, nwB := qs.length / 60 + 1, spiv := c.prep.spiv,
    ch := mkChain (qs.length / 60 + 1) (st.outs.map (toChunks (qs.length / 60 + 1))),
    ev := ev, ec := ec, xe := xe, es := es, bk := bk, er := er }

/-- The joins of a part. -/
def runPart (c : Ctx) (part d : Nat) (qs : List Nat) (st : St) (ev : Array (Nat × Nat))
    (ec es : Array Nat) (xe : Array Chunks) (er : Array Nat) : Stats :=
  if part == 2 then
    let ls := colLists d ec
    (blkOf c qs st ev ec es xe er (mkBucketsL es ls.2.2 (Array.replicate (HB + 1) []))).j3 ls.1 ls.2.1
  else
    let k := blkOf c qs st ev ec es xe er (mkBuckets es es.size (Array.replicate (HB + 1) []))
    if part == 0 then k.cand 0 #[] [] + k.j1 else k.j2

/-- One block of a job. -/
def Ctx.block (c : Ctx) (part d : Nat) (out : Nat → Bool) (ev : Array (Nat × Nat)) (ec : Array Nat)
    (B : List Nat) : Stats :=
  let qs := blkQs c.prep B
  let st := blkSt c.prep qs
  if !(nodupB B && B.all (fun t => decide (t < c.prep.P))) || st.bad then { bad := 1 }
  else
    let rq := blkRq c.prep qs st out
    if rq.any Option.isNone then { bad := 1 }
    else
      let s := runPart c part d qs st ev ec (blkEs c.prep qs rq out ev) (blkXe c.prep qs rq out ev)
        (blkEr qs rq ev)
      { s with rects := s.rects + 1 }

/-- Job `j`: flat index `j / 3` = (plane `j / 12`, colour `(j / 3) % 4`), part `j % 3`. -/
def jobStats (c : Ctx) (j : Nat) : Stats :=
  let fl := j / 3
  let part := j % 3
  let pl := fl / 4
  let d := fl % 4
  let w := c.planeChars pl
  let e := c.events pl d
  let out := fun q => colorOf w.1 w.2 (c.prep.rowOf.getD q 0) != d
  sumList (c.block part d out e.1 e.2) (c.blocks pl d part) {}

/-- Number of jobs for cutoff `W` in a sector. -/
def numJobs (f : CodeFile) (_W : Nat) (sec : Sec) : Nat := 12 * (mkPrep f sec).planes.size

/-- Job `j` found nothing that could be a logical operator of weight `≤ W`. -/
def checkJob (f : CodeFile) (W : Nat) (sec : Sec) (j : Nat) : Bool :=
  (jobStats (mkCtx f W sec) j).bad == 0

end QEDVerify.Check21
