/-
`check01`: runs the jobs of the verified checker of `Check01Def.lean` and prints one JSON
line per job.

  check01 <code.json> <X|Z> <W> <first> <stride> [<ledger>]

runs the jobs `first, first + stride, …` below `numJobs`.  If `<ledger>` is given, jobs
already recorded in that file are skipped and new lines are appended to it (otherwise the
lines go to standard output).  The first line printed describes the input check and the
number of jobs.  `checkJob f W sx j` is `decide (runJob (mkTables f sx) W j < BIG)`; the
tables are computed once and shared by all jobs of the process.
-/
import QEDVerify.Check01Def

open QEDVerify.Check01

def doneJobs (path : String) : IO (Array Nat) := do
  if !(← System.FilePath.pathExists path) then return #[]
  let txt ← IO.FS.readFile path
  let mut out : Array Nat := #[]
  for line in txt.splitOn "\n" do
    match Lean.Json.parse line with
    | .ok j =>
      match j.getObjValAs? Nat "job" with
      | .ok k => out := out.push k
      | .error _ => pure ()
    | .error _ => pure ()
  return out

def main (args : List String) : IO UInt32 := do
  match args with
  | file :: sec :: w :: first :: stride :: rest =>
    let sx := sec == "X"
    let W := w.toNat!
    let first := first.toNat!
    let stride := max 1 stride.toNat!
    let txt ← IO.FS.readFile file
    match parseCode txt with
    | .error e => IO.eprintln s!"parse error: {e}"; return 2
    | .ok f =>
      let t0 ← IO.monoMsNow
      let T := mkTables f sx
      let okIn := inputOK f sx T
      let nj := numJobsT T W
      let t1 ← IO.monoMsNow
      IO.println s!"\{\"input\": {okIn}, \"n\": {f.n}, \"sector\": \"{sec}\", \"cutoff\": {W}, \"step\": {T.step}, \"jobs\": {nj}, \"two_slice_jobs\": {28 * (64 * T.step)}, \"setup_seconds\": {(t1 - t0).toFloat / 1000.0}}"
      (← IO.getStdout).flush
      if !okIn then return 3
      let ledger := rest.head?
      let done ← match ledger with
        | some p => doneJobs p
        | none => pure #[]
      let mut j := first
      let mut bad := false
      while j < nj do
        if !done.contains j then
          let s0 ← IO.monoMsNow
          let r := runJob T W j
          let verdict := decide (r < BIG)
          let s1 ← IO.monoMsNow
          let nodes := if verdict then r % CAND else 0
          let cands := if verdict then r / CAND else 0
          let line := s!"\{\"job\": {j}, \"verdict\": {verdict}, \"nodes\": {nodes}, \"leaves\": \{\"candidates\": {cands}}, \"seconds\": {(s1 - s0).toFloat / 1000.0}, \"host\": \"localhost\"}"
          match ledger with
          | some p =>
            let h ← IO.FS.Handle.mk p IO.FS.Mode.append
            h.putStrLn line
            h.flush
          | none =>
            IO.println line
            (← IO.getStdout).flush
          if !verdict then bad := true
        j := j + stride
      return (if bad then 1 else 0)
  | _ =>
    IO.eprintln "usage: check01 <code.json> <X|Z> <W> <first> <stride> [<ledger>]"
    return 2
