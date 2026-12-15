/-
Executable `check23`: runs the jobs of the verified checker `Check23Def` and prints one JSON
line per job.

  check23 <code.json> <Z|X> <W> info                     sizes, max column degree, numJobs
  check23 <code.json> <Z|X> <W> input                    checkInput for the sector
  check23 <code.json> <Z|X> <W> run <lo> <hi> [step]     jobs lo, lo+step, … below hi
  check23 <code.json> <Z|X> <W> jobs <file>              the jobs listed in the file (one per line)
  check23 <code.json> <Z|X> <W> runD <D> <lo> <hi> [step] the same search with split depth D
                                                         (D = 0: one job per root; for node-count
                                                         comparisons with `qd_exact`)

For job `j` the line printed by `run` has `"verdict": true` exactly when
`checkJob f W sec j = true`: `checkJob f W sec j` is by definition
`(runJob (mkTab f sec) W splitD j).2`, and `run` evaluates that term (the table `mkTab f sec`
is built once and shared by the jobs).  `runD` with `D ≠ splitD` is not covered by the theorem.
-/
import QEDVerify.Check23Def

open QEDVerify.Check23

def fmtSeconds (ns : Nat) : String :=
  let us := ns / 1000
  let frac := toString (us % 1000000)
  s!"{us / 1000000}.{"".pushn '0' (6 - frac.length)}{frac}"

def jobLine (j : Nat) (h : Hint) (v : Bool) (ns : Nat) (host : String) : String :=
  "{\"job\": " ++ toString j ++ ", \"verdict\": " ++ toString v ++
    ", \"nodes\": " ++ toString h.nodes ++
    ", \"leaves\": {\"stabilizer\": " ++ toString h.leaves ++ ", \"weight\": " ++ toString h.pr0 ++
    ", \"count\": " ++ toString h.pr1 ++ ", \"packing\": " ++ toString h.pr2 ++
    ", \"bad\": " ++ toString h.bad ++
    "}, \"seconds\": " ++ fmtSeconds ns ++ ", \"host\": \"" ++ host ++ "\"}"

def runRange (T : Tab) (W D lo hi step : Nat) (host : String) : IO Unit := do
  let out ← IO.getStdout
  let mut j := lo
  while j < hi do
    let t0 ← IO.monoNanosNow
    let r := runJob T W D j
    -- force the evaluation before the clock is read again
    let line0 := toString r.2
    let t1 ← IO.monoNanosNow
    if line0.length > 0 then
      out.putStrLn (jobLine j r.1 r.2 (t1 - t0) host)
      out.flush
    j := j + step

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
    let host := (← IO.getEnv "CHECK23_HOST").getD "localhost"
    let stepOf := fun (more : List String) => match more with
      | s :: _ => max 1 s.toNat!
      | [] => 1
    match cmd, rest with
    | "input", _ =>
      IO.println ("{\"checkInput\": " ++ toString (checkInput f sec) ++ "}")
      return 0
    | "info", _ =>
      let T := mkTab f sec
      IO.println ("{\"n\": " ++ toString T.n ++ ", \"rows\": " ++ toString T.m ++
        ", \"stabilizers\": " ++ toString T.smask.size ++ ", \"maxcol\": " ++ toString T.maxcol ++
        ", \"cutoff\": " ++ toString W ++ ", \"sector\": \"" ++ secS ++
        "\", \"splitD\": " ++ toString splitD ++ ", \"numJobs\": " ++ toString (numJobs f W sec) ++ "}")
      return 0
    | "run", loS :: hiS :: more =>
      let T := mkTab f sec
      runRange T W splitD loS.toNat! (min hiS.toNat! (numJobs f W sec)) (stepOf more) host
      return 0
    | "jobs", listPath :: _ =>
      let T := mkTab f sec
      let total := numJobs f W sec
      let text ← IO.FS.readFile listPath
      for line in text.splitOn "\n" do
        let s := String.ofList (line.toList.filter Char.isDigit)
        if s.length > 0 then
          let j := s.toNat!
          if j < total then runRange T W splitD j (j + 1) 1 host
      return 0
    | "runD", dS :: loS :: hiS :: more =>
      let T := mkTab f sec
      let D := dS.toNat!
      runRange T W D loS.toNat! (min hiS.toNat! (f.n * 2 ^ D)) (stepOf more) host
      return 0
    | _, _ =>
      IO.eprintln "unknown command"
      return 2
  | _ =>
    IO.eprintln "usage: check23 <code.json> <Z|X> <W> info|input|run <lo> <hi> [step]|jobs <file>|runD <D> <lo> <hi> [step]"
    return 2
