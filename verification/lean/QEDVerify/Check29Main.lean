/-
Executable `check29`: runs the jobs of the verified checker `Check29Def` and prints one JSON
line per job.

  check29 <code.json> <Z|X> <W> info                 sizes, block width, number of jobs
  check29 <code.json> <Z|X> <W> input                checkInput for the sector
  check29 <code.json> <Z|X> <W> run <lo> <hi> [step] jobs lo, lo+step, … below hi
  check29 <code.json> <Z|X> <W> cover                the blocks as masks (for comparisons)
  check29 <code.json> <Z|X> <W> dat                  the sector in the input format of the
                                                     solver's `patches` program (for comparisons)
  check29 <code.json> <Z|X> <W> locate q1 q2 …       the jobs whose layer-0 block contains the
                                                     patches of the given qubits

For job `j` the line printed by `run` has `"verdict": true` exactly when
`checkJob f W sec j = true`: the context is `mkCtx f W sec` and the counters are `jobStats` of
it — the terms that `checkJob` is defined by.  Job 0 is the test of the cover.
-/
import QEDVerify.Check29Def

open QEDVerify.Check29

def fmtSeconds (ns : Nat) : String :=
  let ms := ns / 1000000
  let frac := toString (ms % 1000)
  s!"{ms / 1000}.{"".pushn '0' (3 - frac.length)}{frac}"

def jobLine (j : Nat) (st : Stats) (ns : Nat) (host : String) : String :=
  "{\"job\": " ++ toString j ++ ", \"verdict\": " ++ (if st.bad == 0 then "true" else "false") ++
    ", \"nodes\": " ++ toString (st.qnodes + st.fnodes) ++
    ", \"leaves\": {\"bad\": " ++ toString st.bad ++ ", \"rectangles\": " ++ toString st.rects ++
    ", \"logical\": " ++ toString st.logical ++ ", \"cosets\": " ++ toString st.classes ++
    ", \"bounded_nodes\": " ++ toString st.qnodes ++ ", \"cut\": " ++ toString st.cuts ++
    ", \"unbounded_nodes\": " ++ toString st.fnodes ++ ", \"basis_changes\": " ++
    toString st.mrects ++ ", \"edges\": " ++ toString st.edges ++
    "}, \"seconds\": " ++ fmtSeconds ns ++ ", \"host\": \"" ++ host ++ "\"}"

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
    let host := (← IO.getEnv "CHECK29_HOST").getD "localhost"
    match cmd, rest with
    | "input", _ =>
      IO.println ("{\"checkInput\": " ++ toString (checkInput f sec) ++ "}")
      return 0
    | "info", _ =>
      let c := mkCtx f W sec
      IO.println ("{\"n\": " ++ toString c.base.n ++ ", \"patches\": " ++ toString c.base.N ++
        ", \"labels\": " ++ toString c.base.m ++ ", \"rows\": " ++ toString c.base.nR ++
        ", \"cutoff\": " ++ toString W ++ ", \"sector\": \"" ++ secS ++
        "\", \"k\": " ++ toString (W / 3) ++ ", \"width\": " ++ toString c.p ++
        ", \"blocks\": " ++ toString c.cover.length ++
        ", \"numJobs\": " ++ toString (c.cover.length + 1) ++ "}")
      return 0
    | "run", loS :: hiS :: more =>
      let c := mkCtx f W sec
      let total := c.cover.length + 1
      let lo := loS.toNat!
      let hi := min hiS.toNat! total
      let step := match more with
        | s :: _ => max 1 s.toNat!
        | [] => 1
      let out ← IO.getStdout
      let mut j := lo
      while j < hi do
        let t0 ← IO.monoNanosNow
        let st := jobStats c j
        -- force the evaluation before the clock is read again
        let line0 := toString st.bad
        let t1 ← IO.monoNanosNow
        if line0.length > 0 then
          out.putStrLn (jobLine j st (t1 - t0) host)
          out.flush
        j := j + step
      return 0
    | "cover", _ =>
      let c := mkCtx f W sec
      let out ← IO.getStdout
      for B in c.cover do
        out.putStrLn (toString (maskOf B))
      out.flush
      return 0
    | "dat", _ =>
      let b := mkBase f sec
      let out ← IO.getStdout
      out.putStrLn s!"{b.n} {b.N} {b.m}"
      for q in [0:b.n] do
        let tag := (b.g q >>> b.n) % (2 ^ b.m)
        out.putStrLn s!"{b.pa.getD q 0} {b.sa.getD q 0} {b.pb.getD q 0} {b.sb.getD q 0} {tag}"
      out.flush
      return 0
    | "locate", qs =>
      let c := mkCtx f W sec
      let supp := qs.map String.toNat!
      let pas := (supp.map fun q => c.base.pa.getD q 0).eraseDups
      let pbs := (supp.map fun q => c.base.pb.getD q 0).eraseDups
      let jobs := (List.range c.cover.length).filter fun j =>
        pas.all fun t => (c.cover.getD j []).contains t
      let inner := (c.cover.filter fun B => pbs.all fun t => B.contains t).length
      IO.println ("{\"layer0\": " ++ toString pas ++ ", \"layer1\": " ++ toString pbs ++
        ", \"jobs\": " ++ toString (jobs.map (· + 1)) ++ ", \"inner_blocks\": " ++
        toString inner ++ "}")
      return 0
    | _, _ =>
      IO.eprintln "unknown command"
      return 2
  | _ =>
    IO.eprintln "usage: check29 <code.json> <Z|X> <W> info|input|run <lo> <hi> [step]|cover|dat|locate q…"
    return 2
