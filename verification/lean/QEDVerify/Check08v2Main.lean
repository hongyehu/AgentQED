/-
Executable `check08v2`: runs the jobs of the verified checker, generation 2 (`Check08v2Def`),
and prints one JSON line per job.

  check08v2 <code.json> <Z|X> <W> info                 shape, number of jobs, table check
  check08v2 <code.json> <Z|X> <W> input                checkInput2 (both sectors, commutation)
  check08v2 <code.json> <Z|X> <W> run <lo> <hi> [step] jobs lo, lo+step, … below hi
  check08v2 <code.json> <Z|X> <W> jobs                 the job list (for diagnostics)
  check08v2 <code.json> <Z|X> <W> kern <v>             the kernel bases of slice v (diagnostics):
                                                       local → global qubit map, then per basis
                                                       the free positions and the vectors

For job `j` the line printed by `run` has `"verdict": true` exactly when
`checkJob2 f W sec j = true`: the tables are `mkCtx2 f sec`, the job list is
`jobsArr2 (mkCtx2 f sec) W`, and the counters are `jobStats2` of these.
-/
import QEDVerify.Check08v2Def

open QEDVerify.Check08 QEDVerify.Check08v2

def fmtSeconds2 (ns : Nat) : String :=
  let ms := ns / 1000000
  let frac := toString (ms % 1000)
  s!"{ms / 1000}.{"".pushn '0' (3 - frac.length)}{frac}"

def jobLine2 (j : Nat) (kind : String) (st : Stats2) (ns : Nat) (host : String) : String :=
  "{\"job\": " ++ toString j ++ ", \"kind\": \"" ++ kind ++ "\", \"verdict\": " ++
    (if st.bad == 0 then "true" else "false") ++
    ", \"nodes\": " ++ toString st.nodes ++
    ", \"leaves\": {\"bad\": " ++ toString st.bad ++ ", \"in_span\": " ++ toString st.leaves ++
    ", \"rej_weight\": " ++ toString st.rejWt ++ ", \"rej_mismatch\": " ++ toString st.rejMis ++
    ", \"rej_budget\": " ++ toString st.rejNeed ++ ", \"rej_majority\": " ++ toString st.rejMaj ++
    "}, \"local\": " ++ toString st.locals ++
    ", \"seconds\": " ++ fmtSeconds2 ns ++ ", \"host\": \"" ++ host ++ "\"}"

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
    let c := mkCtx2 f sec
    match cmd, rest with
    | "info", _ =>
      let jobs := jobsArr2 c W
      let a := (c.base.tab 0).F
      let nMixed := (mixedJobs c W).length
      IO.println ("{\"n\": " ++ toString c.base.n ++ ", \"M\": " ++ toString c.base.M ++
        ", \"a\": " ++ toString a ++ ", \"b\": " ++ toString (c.base.NS - a) ++
        ", \"slices\": " ++ toString c.base.NS ++ ", \"shift\": " ++ toString c.base.shift ++
        ", \"cutoff\": " ++ toString W ++ ", \"sector\": \"" ++ secS ++
        "\", \"numJobs\": " ++ toString jobs.size ++ ", \"mixedJobs\": " ++ toString nMixed ++
        ", \"kernelDims\": " ++ toString ((List.range c.base.NS).map fun v =>
          ((c.kernsAt v).map fun k => k.basis.length).foldl max 0) ++
        ", \"kernelBases\": " ++ toString ((List.range c.base.NS).map fun v => (c.kernsAt v).length) ++
        ", \"checkCtx2\": " ++ toString (checkCtx2 f sec c) ++ "}")
      return 0
    | "input", _ =>
      IO.println ("{\"checkInput\": " ++ toString (checkInput2 f) ++ "}")
      return 0
    | "run", loS :: hiS :: more =>
      let jobs := jobsArr2 c W
      let lo := loS.toNat!
      let hi := min hiS.toNat! jobs.size
      let step := match more with
        | s :: _ => max 1 s.toNat!
        | [] => 1
      let out ← IO.getStdout
      let mut j := lo
      while j < hi do
        let t0 ← IO.monoNanosNow
        let st := jobStats2 c W jobs j
        let line0 := toString st.bad
        let t1 ← IO.monoNanosNow
        let kind := match jobs[j]? with
          | some (Job2.pure _ _) => "pure"
          | _ => "mixed"
        if line0.length > 0 then
          out.putStrLn (jobLine2 j kind st (t1 - t0) host)
          out.flush
        j := j + step
      out.flush
      return 0
    | "jobs", _ =>
      let jobs := jobsArr2 c W
      let out ← IO.getStdout
      for j in [0:jobs.size] do
        match jobs[j]? with
        | some (Job2.mixed job) =>
          out.putStrLn s!"{j} mixed {job.v} {job.q} {job.p} {" ".intercalate (job.act.map toString)}"
        | some (Job2.pure v i) => out.putStrLn s!"{j} pure {v} {i}"
        | none => pure ()
      out.flush
      return 0
    | "kern", vS :: _ =>
      let v := vS.toNat!
      let t := c.base.tab v
      IO.println ("{\"slice\": " ++ toString v ++ ", \"q\": " ++
        toString ((List.range t.nQ).map t.q) ++ ", \"bases\": [" ++
        ", ".intercalate ((c.kernsAt v).map fun k =>
          "{\"free\": " ++ toString k.free ++ ", \"basis\": " ++ toString k.basis ++ "}") ++ "]}")
      return 0
    | _, _ =>
      IO.eprintln "unknown command"
      return 2
  | _ =>
    IO.eprintln "usage: check08v2 <code.json> <Z|X> <W> info|input|run <lo> <hi> [step]|jobs"
    return 2
