/-
Executable `check06v2`: runs the verified checker of `Check06v2Def.lean` (generation 2 of the
short-polygon checker: torus translations) on a code file.  Same command line as `check06`.

  check06v2 FILE X|Z W D input
        test `checkInput2`, print the shape used and the number of jobs
  check06v2 FILE X|Z W D run FROM TO STEP DONE BUDGET
        the jobs FROM, FROM+STEP, … below TO, each as a whole (E = 0, R = 1, r = 0), skipping the
        job numbers listed in the file DONE ("-" for none); one JSON line per job
  check06v2 FILE X|Z W D part JOB E R RFROM RTO RSTEP DONE BUDGET
        job JOB in parts: the parts r = RFROM, RFROM+RSTEP, … below min(RTO, R) of R at split
        depth E, skipping the part numbers listed in DONE; one JSON line per part
  check06v2 FILE X|Z W D roots FROM TO STEP
        like `run`, with one line per root polygon (agreement test)
  check06v2 FILE X|Z W D guided FROM TO STEP SUPPORT
        positive control: the jobs whose polygon or path lies in a translate of SUPPORT, with the
        qubits of that translate tried first (the order of the candidates is free)
  check06v2 FILE X|Z W D list FROM TO STEP [SUPPORT]
        the canonical root polygons of each job, without growth (debugging)

`run` and `part` evaluate, for each line they print, exactly the expression that defines
`checkPartB2 f W D sec j E R r BUDGET` (`runPrepared2 theOracle (prep f W D sec) a b j E R r u0`
with `(a, b) = shapeOf f sec` and `u0 = { TU.init … with nodeBudget := BUDGET }`), with
`prep …`, the shape and `u0` computed once and shared; the second component of the result carries
the counters.  BUDGET (0 = none) makes the oracle give up after that many nodes of one growth
run; a part that gave up prints `"verdict": false, "aborted": true` and proves nothing.
-/
import Lean.Data.Json
import QEDVerify.Check06v2Def

open QEDVerify.Check06 QEDVerify.Check06v2

def parseCode (s : String) : Except String CodeFile := do
  let j ← Lean.Json.parse s
  let n ← j.getObjValAs? Nat "n"
  let hx ← j.getObjValAs? (List (List Nat)) "hx"
  let hz ← j.getObjValAs? (List (List Nat)) "hz"
  return ⟨n, hx, hz⟩

def statsJson (j E R r B : Nat) (ok : Bool) (st : Stats) (ms : Nat) (host : String) : String :=
  let wit := if st.witness.isEmpty then "" else
    ", \"witness\": [" ++ ", ".intercalate ((sortNat st.witness).map toString) ++ "]"
  s!"\{\"job\": {j}, \"E\": {E}, \"R\": {R}, \"r\": {r}, \"B\": {B}, \"verdict\": {ok}, " ++
  s!"\"aborted\": {decide (st.aborted != 0)}, \"nodes\": {st.nodes}, \"roots\": {st.roots}, " ++
  s!"\"admitted\": {st.admitted}, \"leaves\": \{\"closed_stabilizer\": {st.closed}, " ++
  s!"\"closed_logical\": {st.logical}, \"odd_count\": {st.oddPrune}, \"class_count\": {st.classPrune}, " ++
  s!"\"cuts\": {st.cutPrune}, \"dead_row\": {st.dead}}, \"branch\": {st.branch}, " ++
  s!"\"cuts1\": {st.cuts1}, \"cutsN\": {st.cutsN}, \"cut_rows\": {st.cutRows}, \"marked\": {st.unav}, " ++
  s!"\"seconds\": {ms / 1000}.{(ms % 1000) / 100}{(ms % 100) / 10}{ms % 10}, \"host\": \"{host}\"" ++
  wit ++ "}"

def readNats (path : String) : IO (List Nat) := do
  if path == "-" || path == "" then return []
  let c ← (IO.FS.readFile (System.FilePath.mk path)).toBaseIO
  let cs : List Char := (c.toOption.getD "").toList.map (fun ch => if ch.isDigit then ch else ' ')
  return ((String.ofList cs).splitOn " ").filterMap (fun l => l.toNat?)

/-- All translates of a support under the torus translations of shape `(a, b)`, as masks. -/
def translates (n a b : Nat) (supp : List Nat) : Array ByteArray := Id.run do
  let mut masks : Array ByteArray := #[]
  for di in [0:a] do
    for dj in [0:b] do
      let mut m := zeros n
      for x in supp do
        m := wr m (trQ a b di dj x) 1
      masks := masks.push m
  return masks

def main (args : List String) : IO UInt32 := do
  match args with
  | file :: secS :: wS :: dS :: cmd :: rest =>
    let txt ← IO.FS.readFile file
    let f ← match parseCode txt with
      | .ok f => pure f
      | .error e => do IO.eprintln s!"cannot read {file}: {e}"; return 2
    let sec ← match secS with
      | "X" => pure Sec.X
      | "Z" => pure Sec.Z
      | _ => do IO.eprintln "sector must be X or Z"; return 2
    let W := wS.toNat!
    let D := dS.toNat!
    let hostEnv ← IO.getEnv "QED_HOST"
    let host := match hostEnv with
      | some h => h
      | none => "unknown"
    let out ← IO.getStdout
    let arg : Nat → Nat := fun i => (rest.getD i "0").toNat!
    match cmd with
    | "input" =>
      let t0 ← IO.monoMsNow
      let ok := checkInput2 f sec
      let ok1 := checkInput f sec
      let nj := numJobs f W D sec
      let cx := mkCtx f sec
      let sh := shapeOf f sec
      let t1 ← IO.monoMsNow
      IO.println (s!"\{\"checkInput\": {ok}, \"checkInput_generation1\": {ok1}, \"n\": {f.n}, " ++
        s!"\"checks\": {(checks f sec).length}, " ++
        s!"\"stabilizers\": {(stabs f sec).length}, \"shift\": {cx.m}, \"shape\": [{sh.1}, {sh.2}], " ++
        s!"\"W\": {W}, \"D\": {D}, " ++
        s!"\"gmax\": {gmaxOf W}, \"mooreOK\": {mooreOK W}, \"numJobs\": {nj}, \"ms\": {t1 - t0}}")
      return (if ok then 0 else 1)
    | "run" | "roots" =>
      let P := prep f W D sec
      let sh := shapeOf f sec
      let nj := if P.ok then P.jobs.size else 1
      let frm := arg 0
      let to := min nj (arg 1)
      let step := max 1 (arg 2)
      let done ← readNats (rest.getD 3 "-")
      let budget := arg 4
      let mut doneA : Array Bool := Array.replicate nj false
      for j in done do
        doneA := doneA.setIfInBounds j true
      let u0 := { TU.init P.cx W with nodeBudget := budget }
      let u0 := if cmd == "roots" then { u0 with trace := true } else u0
      let mut allOk := true
      let mut j := frm
      while j < to do
        if !(doneA.getD j false) then
          let t0 ← IO.monoMsNow
          let r := runPrepared2 theOracle P sh.1 sh.2 j 0 1 0 u0
          let ok := r.1
          let t1 ← IO.monoMsNow
          if cmd == "roots" then
            for l in r.2.st.rootLog.reverse do
              IO.println l
          IO.println (statsJson j 0 1 0 budget ok r.2.st (t1 - t0) host)
          out.flush
          if !ok then allOk := false
        j := j + step
      return (if allOk then 0 else 1)
    | "part" =>
      let P := prep f W D sec
      let sh := shapeOf f sec
      let j := arg 0
      let E := arg 1
      let R := max 1 (arg 2)
      let frm := arg 3
      let to := min R (arg 4)
      let step := max 1 (arg 5)
      let done ← readNats (rest.getD 6 "-")
      let budget := arg 7
      let mut doneA : Array Bool := Array.replicate R false
      for r in done do
        doneA := doneA.setIfInBounds r true
      let u0 := { TU.init P.cx W with nodeBudget := budget }
      let mut allOk := true
      let mut r := frm
      while r < to do
        if !(doneA.getD r false) then
          let t0 ← IO.monoMsNow
          let res := runPrepared2 theOracle P sh.1 sh.2 j E R r u0
          let t1 ← IO.monoMsNow
          IO.println (statsJson j E R r budget res.1 res.2.st (t1 - t0) host)
          out.flush
          if !res.1 then allOk := false
        r := r + step
      return (if allOk then 0 else 1)
    | "guided" =>
      -- Positive control: run jobs with the candidates of a given support tried first.  The
      -- translate of the support that contains the job's polygon (or path) is used as the guide.
      let P := prep f W D sec
      let sh := shapeOf f sec
      let nj := P.jobs.size
      let frm := arg 0
      let to := min nj (arg 1)
      let step := max 1 (arg 2)
      let supp ← readNats (rest.getD 3 "-")
      let masks := translates P.cx.n sh.1 sh.2 supp
      let u0 := TU.init P.cx W
      let mut allOk := true
      let mut j := frm
      while j < to do
        let job := P.jobs[j]!
        let qs := match job with
          | .poly p => p
          | .st _ path _ => path
        let mut guide : Array Bool := #[]
        for m in masks do
          if guide.isEmpty && qs.all (fun x => rd m x == 1) then
            guide := (List.range P.cx.n).toArray.map (fun x => rd m x == 1)
        if !guide.isEmpty then
          let t0 ← IO.monoMsNow
          let r := runPrepared2 theOracle P sh.1 sh.2 j 0 1 0 { u0 with guide := guide }
          let t1 ← IO.monoMsNow
          IO.println (statsJson j 0 1 0 0 r.1 r.2.st (t1 - t0) host)
          if !r.1 then allOk := false
        j := j + step
      return (if allOk then 0 else 1)
    | "list" =>
      -- Debugging aid (not part of the check): the canonical root polygons of each job, without
      -- the growth phase.  With a support file only the roots contained in a translate of that
      -- set are printed.
      let P := prep f W D sec
      let sh := shapeOf f sec
      let nj := P.jobs.size
      let frm := arg 0
      let to := min nj (arg 1)
      let step := max 1 (arg 2)
      let supp ← readNats (rest.getD 3 "-")
      let masks := if supp.isEmpty then #[] else translates P.cx.n sh.1 sh.2 supp
      let vis : List Nat → List (List Nat) → Bool × List (List Nat) := fun p u =>
        let L := p.reverse
        if isCanon2 P.cx sh.1 sh.2 L &&
            (supp.isEmpty || masks.any (fun a => L.all (fun x => rd a x == 1)))
        then (true, L :: u) else (true, u)
      let mut total := 0
      let mut j := frm
      while j < to do
        let job := P.jobs[j]!
        let r := match job with
          | .poly p => vis p []
          | .st root path last =>
            dfs vis P.cx (distTable P.cx root) P.gmax root (P.gmax - 1 - path.length) path last []
        for L in r.2.reverse do
          IO.println (s!"{j} {L.length}" ++ L.foldl (fun acc q => acc ++ " " ++ toString q) "")
        total := total + r.2.length
        j := j + step
      IO.eprintln s!"roots listed: {total}"
      return 0
    | _ =>
      IO.eprintln "unknown command"
      return 2
  | _ =>
    IO.eprintln "usage: check06v2 FILE X|Z W D (input | run … | part … | roots … | guided … | list …)"
    return 2
