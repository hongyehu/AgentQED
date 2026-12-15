/-
Executable `check08`: runs the jobs of the verified checker `Check08Def` and prints one JSON
line per job.

  check08 <code.json> <Z|X> <W> info                 shape, number of jobs, table check
  check08 <code.json> <Z|X> <W> input                checkInput (both sectors and commutation)
  check08 <code.json> <Z|X> <W> run <lo> <hi> [step] jobs lo, lo+step, … below hi
  check08 <code.json> <Z|X> <W> jobs                 the job list (for diagnostics)
  check08 <code.json> <Z|X> <W> export               the sector in the input format of the
                                                     solver's `slices` program (for comparisons)

For job `j` the line printed by `run` has `"verdict": true` exactly when
`checkJob f W sec j = true`: the tables are `mkCtx f sec`, the job list is
`jobsArr (mkCtx f sec) W`, and the counters are `jobStats` of these — the terms that `checkJob`
is defined by.
-/
import QEDVerify.Check08Def

open QEDVerify.Check08

def fmtSeconds (ns : Nat) : String :=
  let ms := ns / 1000000
  let frac := toString (ms % 1000)
  s!"{ms / 1000}.{"".pushn '0' (3 - frac.length)}{frac}"

def jobLine (j : Nat) (st : Stats) (ns : Nat) (host : String) : String :=
  "{\"job\": " ++ toString j ++ ", \"verdict\": " ++ (if st.bad == 0 then "true" else "false") ++
    ", \"nodes\": " ++ toString st.nodes ++
    ", \"leaves\": {\"bad\": " ++ toString st.bad ++ ", \"in_span\": " ++ toString st.leaves ++
    ", \"rej_weight\": " ++ toString st.rejWt ++ ", \"rej_mismatch\": " ++ toString st.rejMis ++
    ", \"rej_budget\": " ++ toString st.rejNeed ++ "}, \"local\": " ++ toString st.locals ++
    ", \"seconds\": " ++ fmtSeconds ns ++ ", \"host\": \"" ++ host ++ "\"}"

/-- The row in the labelling that `slices.cpp` expects (slice `v`, fibre `f'` of the slice,
position `t`), sorted. -/
def presented (c : Ctx) (a b : Nat) (row : List Nat) : List Nat :=
  let m := row.map fun g =>
    let v := c.slAt g
    let l := c.locAt g
    c.M * (if v < a then a * (l / c.M) + v else a * a + b * (v - a) + l / c.M) + l % c.M
  (m.toArray.qsort (· < ·)).toList

def rowText (r : List Nat) : String :=
  " ".intercalate ((toString r.length) :: r.map toString)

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
    let host := (← IO.getEnv "CHECK08_HOST").getD "localhost"
    let c := mkCtx f sec
    match cmd, rest with
    | "info", _ =>
      let jobs := jobsArr c W
      let a := (c.tab 0).F
      IO.println ("{\"n\": " ++ toString c.n ++ ", \"M\": " ++ toString c.M ++ ", \"a\": " ++
        toString a ++ ", \"b\": " ++ toString (c.NS - a) ++ ", \"slices\": " ++ toString c.NS ++
        ", \"shift\": " ++ toString c.shift ++ ", \"cutoff\": " ++ toString W ++
        ", \"sector\": \"" ++ secS ++ "\", \"numJobs\": " ++ toString jobs.size ++
        ", \"checkCtx\": " ++ toString (checkCtx f sec c) ++ "}")
      return 0
    | "input", _ =>
      IO.println ("{\"checkInput\": " ++ toString (checkInput f) ++ "}")
      return 0
    | "run", loS :: hiS :: more =>
      let jobs := jobsArr c W
      let lo := loS.toNat!
      let hi := min hiS.toNat! jobs.size
      let step := match more with
        | s :: _ => max 1 s.toNat!
        | [] => 1
      let out ← IO.getStdout
      let mut j := lo
      while j < hi do
        let t0 ← IO.monoNanosNow
        let st := jobStats c W jobs j
        -- force the evaluation before the clock is read again
        let line0 := toString st.bad
        let t1 ← IO.monoNanosNow
        if line0.length > 0 then
          out.putStrLn (jobLine j st (t1 - t0) host)
        j := j + step
      out.flush
      return 0
    | "jobs", _ =>
      -- the job list: number, root slice, least position, second-least position (0 = none),
      -- active set
      let jobs := jobsArr c W
      let out ← IO.getStdout
      for j in [0:jobs.size] do
        match jobs[j]? with
        | some job =>
          out.putStrLn s!"{j} {job.v} {job.q} {job.p} {" ".intercalate (job.act.map toString)}"
        | none => pure ()
      out.flush
      return 0
    | "export", _ =>
      let a := (c.tab 0).F
      let b := c.NS - a
      let H := (hRows f sec).toArray
      let S := sRows f sec
      IO.println s!"{c.M} {S.length} {if c.shift then 1 else 0} {if sec == Sec.X then 1 else 0}"
      for r in [0:b] do
        for j in [0:a] do
          for t in [0:c.M] do
            IO.println (rowText (presented c a b (H.getD ((c.tab j).rowAt r t) [])))
      for s in S do
        IO.println (rowText (presented c a b s))
      return 0
    | _, _ =>
      IO.eprintln "unknown command"
      return 2
  | _ =>
    IO.eprintln "usage: check08 <code.json> <Z|X> <W> info|input|run <lo> <hi> [step]|jobs|export"
    return 2
