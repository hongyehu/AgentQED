/-
Executable `check21`: runs the jobs of the verified checker `Check21Def` and prints one JSON line
per job.

  check21 <code.json> <Z|X> <W> info                 sizes, planes, number of jobs, blocks per part
  check21 <code.json> <Z|X> <W> input                checkInput for the sector (and its parts)
  check21 <code.json> <Z|X> <W> run <lo> <hi> [step] jobs lo, lo+step, … below hi
  check21 <code.json> <Z|X> <W> jobs <file>          the job numbers listed in the file
  check21 <code.json> <Z|X> <W> prof <job> <nblocks> the first blocks of a job with timings
  check21 <code.json> <Z|X> <W> locate q1 q2 …       the flat indices and rotations under which
                                                     the given support has at most three events
                                                     outside the main rows (positive controls)
  check21 <code.json> <Z|X> <W> blockrun <job> <k> <rot> q1 q2 …
                                                     the first k blocks of the job that contain the
                                                     occupied main rows of the support rotated by
                                                     rot (positive control on single blocks)
  check21 <code.json> <Z|X> <W> planes               the colour string of every stored plane (for
                                                     comparison with the solver's flats.dat)

For job `j` the line printed by `run` has `"verdict": true` exactly when
`checkJob f W sec j = true`: the context is `mkCtx f W sec` and the counters are `jobStats` of
it — the terms that `checkJob` is defined by.

Counters of a line: `blocks`; `events` (outside events of the flat index); `probes` (part 2:
pairs of events of the first two colours, times blocks; computed from the sizes); `cands`
(candidates handed to the coset search, including the zero candidate once per block of part 0);
`nodes` (nodes of the coset searches).
-/
import QEDVerify.Check21Def

open QEDVerify.Check29 (Stats parseCode Sec commOK hRows sRows CodeFile rowAt St Chunks toChunks lowBits cxor)
open QEDVerify.Check21

def fmtSeconds (ns : Nat) : String :=
  let ms := ns / 1000000
  let frac := toString (ms % 1000)
  s!"{ms / 1000}.{"".pushn '0' (3 - frac.length)}{frac}"

/-- Sizes of the two lists of part 2 whose pairs are probed (as `Ctx.block` chooses them). -/
def colSizes (ec : Array Nat) (d : Nat) : Nat × Nat :=
  let ls := colLists d ec
  (ls.1.length, ls.2.1.length)

def jobLine (j : Nat) (st : Stats) (nev probes : Nat) (ns : Nat) (host : String) : String :=
  "{\"job\": " ++ toString j ++ ", \"verdict\": " ++ (if st.bad == 0 then "true" else "false") ++
    ", \"plane\": " ++ toString (j / 12) ++ ", \"colour\": " ++ toString ((j / 3) % 4) ++
    ", \"part\": " ++ toString (j % 3) ++
    ", \"blocks\": " ++ toString st.rects ++ ", \"events\": " ++ toString nev ++
    ", \"probes\": " ++ toString probes ++ ", \"cands\": " ++ toString st.edges ++
    ", \"nodes\": " ++ toString st.qnodes ++ ", \"bad\": " ++ toString st.bad ++
    ", \"seconds\": " ++ fmtSeconds ns ++ ", \"host\": \"" ++ host ++ "\"}"

def runJob (c : Ctx) (j : Nat) (host : String) : IO String := do
  let t0 ← IO.monoNanosNow
  let st := jobStats c j
  let s0 := toString st.bad
  let t1 ← IO.monoNanosNow
  let fl := j / 3
  let e := c.events (fl / 4) (fl % 4)
  let probes := if j % 3 == 2 then
      let sz := colSizes e.2 (fl % 4)
      st.rects * (sz.1 * sz.2)
    else 0
  if s0.length > 0 then
    return jobLine j st e.1.size probes (t1 - t0) host
  else return ""

/-- Diagnostics: the blocks of one job with their times. -/
def profJob (c : Ctx) (j : Nat) (maxBlocks : Nat) : IO Unit := do
  let so ← IO.getStdout
  let fl := j / 3
  let part := j % 3
  let pl := fl / 4
  let d := fl % 4
  let w := c.planeChars pl
  let e := c.events pl d
  let out := fun q => colorOf w.1 w.2 (c.prep.rowOf.getD q 0) != d
  let blks := c.blocks pl d part
  so.putStrLn s!"job {j} plane {pl} colour {d} part {part} main {(c.mainRows pl d).length} blocks {blks.length} events {e.1.size}"
  so.flush
  let mut i := 0
  for B in blks do
    if i ≥ maxBlocks then break
    i := i + 1
    let t0 ← IO.monoNanosNow
    let s := c.block part d out e.1 e.2 B
    let s0 := toString s.bad
    let t1 ← IO.monoNanosNow
    so.putStrLn s!"block rows {B.length} bad {s0} cands {s.edges} nodes {s.qnodes} {fmtSeconds (t1 - t0)}"
    so.flush


def main (args : List String) : IO UInt32 := do
  match args with
  | path :: secS :: wS :: cmd :: rest =>
    let text ← IO.FS.readFile path
    let f ← match parseCode text with
      | .ok f => pure f
      | .error e => throw (IO.userError s!"cannot parse {path}: {e}")
    let sec ← match secS with
      | "Z" => pure Sec.Z
      | "X" => pure Sec.X
      | _ => throw (IO.userError "sector must be Z or X")
    let W := wS.toNat!
    let host := (← IO.getEnv "CHECK21_HOST").getD "localhost"
    let out ← IO.getStdout
    match cmd, rest with
    | "input", _ =>
      let t0 ← IO.monoNanosNow
      let p := mkPrep f sec
      let a1 := commOK f
      let a3 := scolOK p
      let a5 := primOK p
      let a6 := shiftOK p
      let a7 := lamOK p
      let s := toString (a1 && a3 && a5 && a6 && a7)
      let t1 ← IO.monoNanosNow
      let a8 := planesOK p
      let s8 := toString a8
      let t2 ← IO.monoNanosNow
      let all := checkInput f sec
      IO.println ("{\"checkInput\": " ++ toString all ++ ", \"commOK\": " ++ toString a1 ++
        ", \"scolOK\": " ++ toString a3 ++ ", \"primOK\": " ++ toString a5 ++
        ", \"shiftOK\": " ++ toString a6 ++ ", \"lamOK\": " ++ toString a7 ++
        ", \"planesOK\": " ++ s8 ++ ", \"n\": " ++ toString p.n ++ ", \"P\": " ++
        toString p.P ++ ", \"planes\": " ++ toString p.planes.size ++ ", \"numJobs\": " ++
        toString (numJobs f W sec) ++ ", \"seconds_tables\": " ++ fmtSeconds (t1 - t0) ++
        ", \"seconds_planes\": " ++ fmtSeconds (t2 - t1) ++ (if s.isEmpty then "x" else "") ++ "}")
      return 0
    | "info", _ =>
      let c := mkCtx f W sec
      let np := c.prep.planes.size
      let mut b : Array Nat := #[0, 0, 0]
      let mut pr := 0
      for pl in [0:np] do
        for d in [0:4] do
          for part in [0:3] do
            let nb := (c.blocks pl d part).length
            b := b.modify part (· + nb)
            if part == 2 then
              let sz := colSizes (c.events pl d).2 d
              pr := pr + nb * sz.1 * sz.2
      IO.println ("{\"n\": " ++ toString c.prep.n ++ ", \"P\": " ++ toString c.prep.P ++
        ", \"planes\": " ++ toString np ++ ", \"numJobs\": " ++ toString (12 * np) ++
        ", \"W\": " ++ toString W ++ ", \"blocks\": " ++ toString b.toList ++
        ", \"probes_part2\": " ++ toString pr ++ "}")
      return 0
    | "run", loS :: hiS :: more =>
      let c := mkCtx f W sec
      let total := 12 * c.prep.planes.size
      let lo := loS.toNat!
      let hi := min hiS.toNat! total
      let step := match more with
        | s :: _ => max 1 s.toNat!
        | [] => 1
      let mut j := lo
      while j < hi do
        let line ← runJob c j host
        out.putStrLn line
        out.flush
        j := j + step
      return 0
    | "jobs", file :: _ =>
      let c := mkCtx f W sec
      let total := 12 * c.prep.planes.size
      let txt ← IO.FS.readFile file
      for tok in txt.splitOn "\n" do
        let s := String.ofList (tok.toList.filter Char.isDigit)
        if s.isEmpty then continue
        let j := s.toNat!
        if j < total then
          let line ← runJob c j host
          out.putStrLn line
          out.flush
      return 0
    | "prof", jS :: mS :: _ =>
      let c := mkCtx f W sec
      profJob c jS.toNat! mS.toNat!
      return 0
    | "planes", _ =>
      let c := mkCtx f W sec
      for pl in [0:c.prep.planes.size] do
        let w := c.planeChars pl
        out.putStrLn (String.ofList ((List.range c.prep.P).map fun t =>
          Char.ofNat (48 + colorOf w.1 w.2 t)))
      out.flush
      return 0
    | "blockrun", jS :: kS :: rS :: qs =>
      let c := mkCtx f W sec
      let j := jS.toNat!
      let a := rS.toNat!
      let fl := j / 3
      let part := j % 3
      let pl := fl / 4
      let d := fl % 4
      let p := c.prep
      let w := c.planeChars pl
      let supp := qs.map String.toNat!
      let mult : Array Nat := supp.foldl (fun arr q => arr.modify (p.rowOf.getD q 0) (· + 1))
        (Array.replicate p.P 0)
      let occ := (List.range p.P).filter fun t =>
        mult.getD ((t + a) % p.P) 0 > 0 && colorOf w.1 w.2 t == d
      let e := c.events pl d
      let outF := fun q => colorOf w.1 w.2 (p.rowOf.getD q 0) != d
      let blks := (c.blocks pl d part).filter fun B => occ.all fun t => B.contains t
      IO.println s!"job {j} part {part} occupied main rows {occ} blocks containing them {blks.length}"
      for B in blks.take kS.toNat! do
        let t0 ← IO.monoNanosNow
        let st := c.block part d outF e.1 e.2 B
        let s0 := toString st.bad
        let t1 ← IO.monoNanosNow
        IO.println s!"block {B} bad {s0} cands {st.edges} nodes {st.qnodes} {fmtSeconds (t1 - t0)}"
      return 0
    | "locate", qs =>
      let c := mkCtx f W sec
      let p := c.prep
      let supp := qs.map String.toNat!
      let mult : Array Nat := supp.foldl (fun a q => a.modify (p.rowOf.getD q 0) (· + 1))
        (Array.replicate p.P 0)
      let k := supp.length / 2
      let mut found := 0
      for pl in [0:p.planes.size] do
        let w := c.planeChars pl
        for a in [0:p.P] do
          for d in [0:4] do
            let mut outEv := 0
            let mut outCols : List Nat := []
            let mut mainOcc : List Nat := []
            for t in [0:p.P] do
              let mt := mult.getD ((t + a) % p.P) 0 / 2
              if mt > 0 then
                if colorOf w.1 w.2 t == d then mainOcc := t :: mainOcc
                else
                  outEv := outEv + mt
                  outCols := List.replicate mt (colorOf w.1 w.2 t) ++ outCols
            let ok := outEv ≤ 1 || (outEv == 2 && outCols.eraseDups.length == 1) ||
              (outEv == 3 && outCols.eraseDups.length == 3)
            if ok then
              let part := if outEv ≤ 1 then 0 else if outEv == 2 then 1 else 2
              let blks := c.blocks pl d part
              let bi := (List.range blks.length).filter fun i =>
                mainOcc.all fun t => (blks.getD i []).contains t
              let j := 3 * (4 * pl + d) + part
              found := found + 1
              if found ≤ 40 then
                IO.println ("{\"plane\": " ++ toString pl ++ ", \"rotation\": " ++ toString a ++
                  ", \"colour\": " ++ toString d ++ ", \"outside_events\": " ++ toString outEv ++
                  ", \"main_rows\": " ++ toString (c.mainRows pl d).length ++
                  ", \"occupied_main\": " ++ toString mainOcc.length ++ ", \"k\": " ++
                  toString k ++ ", \"job\": " ++ toString j ++ ", \"blocks_containing\": " ++
                  toString bi.length ++ "}")
      IO.println ("{\"found\": " ++ toString found ++ "}")
      return 0
    | _, _ =>
      IO.eprintln "unknown command"
      return 2
  | _ =>
    IO.eprintln "usage: check21 <code.json> <Z|X> <W> info|input|run <lo> <hi> [step]|jobs <file>|prof <job> <n>|locate q…|blockrun <job> <k> <rot> q…|planes"
    return 2
