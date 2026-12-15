/-
Executable `check11`: runs the jobs of the verified checker for code11–code13 (`Check11Def`),
one JSON line per job.

  check11 <code.json> <Z|X> <W> info                 shape, numbers of jobs, table check
  check11 <code.json> <Z|X> <W> input                checkInput11 (both sectors, commutation)
  check11 <code.json> <Z|X> <W> run <lo> <hi> [step] jobs lo, lo+step, … below hi
  check11 <code.json> <Z|X> <W> jobs                 the job list (diagnostics)
  check11 <code.json> <Z|X> <W> plan <v>             the top-level plan of slice v (diagnostics)

For job `j` the line printed by `run` has `"verdict": true` exactly when
`checkJob11 f W sec j = true`: the tables are `mkCtx11 f sec`, the job list is
`jobsArr11 (mkCtx11 f sec) W`, and the counters are `jobStats11` of these.
-/
import QEDVerify.Check11Def

open QEDVerify.Check08 QEDVerify.Check08v2 QEDVerify.Check11

def fmtSeconds11 (ns : Nat) : String :=
  let ms := ns / 1000000
  let frac := toString (ms % 1000)
  s!"{ms / 1000}.{"".pushn '0' (3 - frac.length)}{frac}"

def jobLine11 (j : Nat) (kind : String) (st : Stats2) (ns : Nat) (host : String) : String :=
  let common := "{\"job\": " ++ toString j ++ ", \"kind\": \"" ++ kind ++ "\", \"verdict\": " ++
    (if st.bad == 0 then "true" else "false")
  let body :=
    if kind == "cover" then
      ", \"masks\": " ++ toString st.rejWt ++ ", \"domains\": " ++ toString st.nodes ++
      ", \"kernels\": " ++ toString st.rejMis ++ ", \"steps\": " ++ toString st.rejNeed ++
      ", \"walks\": " ++ toString st.rejMaj ++ ", \"words\": " ++ toString st.locals ++
      ", \"leaves\": {\"bad\": " ++ toString st.bad ++ ", \"in_span\": " ++ toString st.leaves ++ "}"
    else
      ", \"nodes\": " ++ toString st.nodes ++
      ", \"leaves\": {\"bad\": " ++ toString st.bad ++ ", \"in_span\": " ++ toString st.leaves ++
      ", \"rej_weight\": " ++ toString st.rejWt ++ ", \"rej_mismatch\": " ++ toString st.rejMis ++
      ", \"rej_budget\": " ++ toString st.rejNeed ++ ", \"rej_majority\": " ++ toString st.rejMaj ++
      "}, \"local\": " ++ toString st.locals
  common ++ body ++ ", \"seconds\": " ++ fmtSeconds11 ns ++ ", \"host\": \"" ++ host ++ "\"}"

def addStats (a b : Stats2) : Stats2 :=
  { bad := a.bad + b.bad, nodes := a.nodes + b.nodes, locals := a.locals + b.locals,
    leaves := a.leaves + b.leaves, rejWt := a.rejWt + 1, rejMis := a.rejMis + b.rejMis,
    rejNeed := a.rejNeed + b.rejNeed, rejMaj := a.rejMaj + b.rejMaj }

def kindOf (job : Option Job11) : String :=
  match job with
  | some (Job11.mixed _) => "mixed"
  | some (Job11.pure _ _) => "pure"
  | some (Job11.cover _ _ _ _) => "cover"
  | none => "none"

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
    let host := (← IO.getEnv "CHECK11_HOST").getD "localhost"
    if cmd == "input" then
      IO.println ("{\"checkInput\": " ++ toString (checkInput11 f) ++
        ", \"checkExch\": " ++ toString (checkExch11 f) ++ "}")
      return 0
    let c := mkCtx11 f sec
    match cmd, rest with
    | "info", _ =>
      let jobs := jobsArr11 c W
      let a := (c.tab 0).F
      let nMixed := (mixedJobs c.c2 W).length
      let nCover := jobs.toList.countP fun j => kindOf (some j) == "cover"
      IO.println ("{\"n\": " ++ toString c.c2.base.n ++ ", \"M\": " ++ toString c.c2.base.M ++
        ", \"a\": " ++ toString a ++ ", \"b\": " ++ toString (c.c2.base.NS - a) ++
        ", \"slices\": " ++ toString c.c2.base.NS ++ ", \"shift\": " ++ toString c.c2.base.shift ++
        ", \"cutoff\": " ++ toString W ++ ", \"sector\": \"" ++ secS ++
        "\", \"numJobs\": " ++ toString jobs.size ++ ", \"mixedJobs\": " ++ toString nMixed ++
        ", \"coverJobs\": " ++ toString nCover ++
        ", \"kernelDims\": " ++ toString ((List.range c.c2.base.NS).map fun v =>
          ((c.c2.kernsAt v).map fun k => k.basis.length).foldl max 0) ++
        ", \"cover\": " ++ toString ((List.range c.c2.base.NS).map c.covAt) ++
        ", \"checkCtx11\": " ++ toString (checkCtx11 f sec c) ++ "}")
      return 0
    | "run", loS :: hiS :: more =>
      let jobs := jobsArr11 c W
      let lo := loS.toNat!
      let hi := min hiS.toNat! jobs.size
      let step := match more with
        | s :: _ => max 1 s.toNat!
        | [] => 1
      let out ← IO.getStdout
      let mut j := lo
      while j < hi do
        let t0 ← IO.monoNanosNow
        let st := jobStats11 c W jobs j
        let line0 := toString st.bad
        let t1 ← IO.monoNanosNow
        if line0.length > 0 then
          out.putStrLn (jobLine11 j (kindOf jobs[j]?) st (t1 - t0) host)
          out.flush
        j := j + step
      out.flush
      return 0
    | "jobs", _ =>
      let jobs := jobsArr11 c W
      let out ← IO.getStdout
      for j in [0:jobs.size] do
        match jobs[j]? with
        | some (Job11.mixed job) =>
          out.putStrLn s!"{j} mixed {job.v} {job.q} {job.p} {" ".intercalate (job.act.map toString)}"
        | some (Job11.pure v i) => out.putStrLn s!"{j} pure {v} {i}"
        | some (Job11.cover v gi lo hi) => out.putStrLn s!"{j} cover {v} {gi} {lo} {hi}"
        | none => pure ()
      out.flush
      return 0
    | "cov", vS :: loS :: hiS :: _ =>
      -- the cover search on the top-level combinations lo ≤ cc < hi of slice v (diagnostics)
      let t0 ← IO.monoNanosNow
      let st := runCover c W vS.toNat! 0 loS.toNat! hiS.toNat! {}
      let line0 := toString st.bad
      let t1 ← IO.monoNanosNow
      if line0.length > 0 then IO.println (jobLine11 0 "cover" st (t1 - t0) host)
      return 0
    | "sample", vS :: strideS :: offS :: _ =>
      -- the cover search on every `stride`-th normal top-level combination (projection)
      let v := vS.toNat!
      let t := c.tab v
      let p := topPlan c W v
      let g := p.groups.getD 0 []
      let full := (1 <<< t.nQ) - 1
      let sy := (topSym c v p).getD default
      let useSym := (topSym c v p).isSome && symOK c v p sy
      let stride := strideS.toNat!
      let off := offS.toNat!
      let mut nNormal := 0
      let mut st : Stats2 := {}
      let mut tot := 0
      let mut maxT := 0
      let mut maxC := 0
      for cc in [1:2 ^ g.length] do
        if !useSym || isNormal sy cc then
          if nNormal % stride == off then
            IO.eprintln s!"start {cc}"
            let t0 ← IO.monoNanosNow
            let st1 := exhaust c W v coverFuel (domSel c.rm v p.e (t.rowsAt p.e).size (xorsel g cc) full) {}
            let b := toString st1.bad
            let t1 ← IO.monoNanosNow
            if b.length > 0 then
              st := addStats st st1
              tot := tot + (t1 - t0)
              if t1 - t0 > maxT then
                maxT := t1 - t0
                maxC := cc
              if t1 - t0 > 500000000 || st.rejWt % 100 == 0 then
                IO.println (jobLine11 cc "cover" st1 (t1 - t0) ("n=" ++ toString st.rejWt ++
                  " tot=" ++ fmtSeconds11 tot))
                (← IO.getStdout).flush
          nNormal := nNormal + 1
      IO.println ("{\"normal\": " ++ toString nNormal ++ ", \"sampled\": " ++ toString st.rejWt ++
        ", \"seconds\": " ++ fmtSeconds11 tot ++ ", \"max_seconds\": " ++ fmtSeconds11 maxT ++
        ", \"max_cc\": " ++ toString maxC ++ ", \"bad\": " ++ toString st.bad ++
        ", \"domains\": " ++ toString st.nodes ++ ", \"kernels\": " ++ toString st.rejMis ++
        ", \"steps\": " ++ toString st.rejNeed ++ ", \"walks_info\": " ++ toString st.rejMaj ++
        ", \"words\": " ++ toString st.locals ++ "}")
      return 0
    | "findjob", qS :: _ =>
      -- the cover job that must reach a given pure word (qubits of the file, comma separated):
      -- the first top-level combination avoiding its rows, normalised (diagnostics, sanity tests)
      let qs := (qS.splitOn ",").map String.toNat!
      let u := c.c2.base.slAt (qs.headD 0)
      let r := c.repAt u
      let t := c.tab r
      let w := qs.foldl (fun a g => a ||| (1 <<< c.c2.base.locAt g)) 0
      let p := topPlan c W r
      let g := p.groups.getD 0 []
      let e := p.e
      let occ := (List.range t.nQ).foldl (fun a l => if w.testBit l then a ||| t.c l e else a) 0
      let sy := (topSym c r p).getD default
      let useSym := (topSym c r p).isSome && symOK c r p sy
      let mut found := 0
      for cc in [1:2 ^ g.length] do
        if found == 0 && xorsel g cc &&& occ == 0 then found := cc
      let mut best := found
      let mut d := found
      if useSym then
        for _ in [0:sy.ord] do
          d := symR sy d
          if d < best then best := d
      let jobs := jobsArr11 c W
      let mut jix := jobs.size
      for j in [0:jobs.size] do
        match jobs[j]? with
        | some (Job11.cover v gi lo hi) =>
          if v == r && gi == 0 && lo ≤ best && best < hi then jix := j
        | _ => pure ()
      IO.println ("{\"slice\": " ++ toString u ++ ", \"rep\": " ++ toString r ++
        ", \"weight\": " ++ toString qs.length ++ ", \"rows_met\": " ++ toString (popN occ) ++
        ", \"cc\": " ++ toString found ++ ", \"normal_cc\": " ++ toString best ++
        ", \"job\": " ++ toString jix ++ "}")
      return 0
    | "each", vS :: loS :: hiS :: _ =>
      -- the cover search on each top-level combination separately (diagnostics)
      for cc in [loS.toNat!:hiS.toNat!] do
        let t0 ← IO.monoNanosNow
        let st := runCover c W vS.toNat! 0 cc (cc + 1) {}
        let line0 := toString st.bad
        let t1 ← IO.monoNanosNow
        if line0.length > 0 then
          IO.println (jobLine11 cc "cover" st (t1 - t0) host)
          (← IO.getStdout).flush
      return 0
    | "trace", vS :: ccS :: depthS :: _ =>
      -- the decisions of `exhaust` below one top-level combination, to a given depth (diagnostics)
      let v := vS.toNat!
      let t := c.tab v
      let p := topPlan c W v
      let g := p.groups.getD 0 []
      let full := (1 <<< t.nQ) - 1
      let D0 := domSel c.rm v p.e (t.rowsAt p.e).size (xorsel g ccS.toNat!) full
      let maxDepth := depthS.toNat!
      let rec go (fuel depth D : Nat) : IO Unit := do
        match fuel with
        | 0 => IO.println "fuel"
        | fuel + 1 =>
          let ind := "".pushn ' ' (2 * depth)
          let D1 := peel t c.rm v (t.nQ + 1) D
          if D1 == 0 then IO.println s!"{ind}empty |D|={popN D}"
          else
            let k := kernD t (c.vecs.getD v #[]) D1
            let d := k.basis.length
            let live := D1 &&& orAll k.basis
            if d == 0 then IO.println s!"{ind}d=0 |D1|={popN D1}"
            else if d ≤ leafDim then IO.println s!"{ind}walk d={d} words={2 ^ d}"
            else
              let ks := infoChainW t (c.vecs.getD v #[]) D1 k W
              let words := ks.length * binomSum d (W / ks.length)
              if decide (words ≤ infoBudget) && infoOK t D1 ks then
                IO.println s!"{ind}info d={d} live={popN live} m={ks.length} words={words}"
              else
                match planFor c W v d live with
                | none => IO.println s!"{ind}WALK-ALL d={d} live={popN live}"
                | some pl =>
                  let nch := (pl.groups.map fun gr => 2 ^ gr.length - 1).sum
                  IO.println s!"{ind}plan d={d} live={popN live} e={pl.e} dims={pl.groups.map List.length} children={nch}"
                  if depth < maxDepth then
                    for gr in pl.groups do
                      for cc in [1:2 ^ gr.length] do
                        go fuel (depth + 1) (domSel c.rm v pl.e (t.rowsAt pl.e).size (xorsel gr cc) live)
      go 10 0 D0
      return 0
    | "prof", vS :: loS :: hiS :: _ =>
      -- timing of the phases of the top-level combinations lo ≤ cc < hi of slice v (diagnostics)
      let v := vS.toNat!
      let t := c.tab v
      let p := topPlan c W v
      let g := p.groups.getD 0 []
      let full := (1 <<< t.nQ) - 1
      let mut tDom := 0
      let mut tPeel := 0
      let mut tKer := 0
      let mut tChk := 0
      let mut nEmpty := 0
      let mut nZero := 0
      let mut nNz := 0
      let mut sumD0 := 0
      let mut sumD1 := 0
      let mut dims : Array Nat := Array.replicate 400 0
      for cc in [loS.toNat!:hiS.toNat!] do
        let t0 ← IO.monoNanosNow
        let D0 := domSel c.rm v p.e (t.rowsAt p.e).size (xorsel g cc) full
        let a0 := popN D0
        let t1 ← IO.monoNanosNow
        let D1 := peel t c.rm v (t.nQ + 1) D0
        let a1 := popN D1
        let t2 ← IO.monoNanosNow
        tDom := tDom + (t1 - t0) + (if a0 == 0 then 1 else 0)
        tPeel := tPeel + (t2 - t1) + (if a1 == 0 then 1 else 0)
        sumD0 := sumD0 + a0
        sumD1 := sumD1 + a1
        if D1 == 0 then nEmpty := nEmpty + 1
        else
          let k := kernD t (c.vecs.getD v #[]) D1
          let d := k.basis.length
          let t3 ← IO.monoNanosNow
          let ok := chkCertD t D1 k
          let t4 ← IO.monoNanosNow
          tKer := tKer + (t3 - t2) + (if d == 0 then 1 else 0)
          tChk := tChk + (t4 - t3) + (if ok then 1 else 0)
          if d == 0 then nZero := nZero + 1 else nNz := nNz + 1
          dims := dims.modify (min d 399) (· + 1)
      IO.println ("{\"empty_after_peel\": " ++ toString nEmpty ++ ", \"zero_kernel\": " ++
        toString nZero ++ ", \"nonzero_kernel\": " ++ toString nNz ++
        ", \"sumD0\": " ++ toString sumD0 ++ ", \"sumD1\": " ++ toString sumD1 ++
        ", \"ms_dom\": " ++ toString (tDom / 1000000) ++ ", \"ms_peel\": " ++
        toString (tPeel / 1000000) ++ ", \"ms_ker\": " ++ toString (tKer / 1000000) ++
        ", \"ms_chk\": " ++ toString (tChk / 1000000) ++ ", \"dims\": " ++
        toString ((List.range 400).filterMap fun i =>
          if dims.getD i 0 > 0 then some (i, dims.getD i 0) else none) ++ "}")
      return 0
    | "plan", vS :: _ =>
      let v := vS.toNat!
      let p := topPlan c W v
      IO.println ("{\"slice\": " ++ toString v ++ ", \"cell\": " ++ toString p.e ++
        ", \"planOK\": " ++ toString (planOK (c.tab v) W p) ++
        ", \"sym\": " ++ (match topSym c v p with
          | some sy => "{\"k\": " ++ toString sy.k ++ ", \"ord\": " ++ toString sy.ord ++
              ", \"symOK\": " ++ toString (symOK c v p sy) ++ "}"
          | none => "null") ++
        ", \"groups\": " ++ toString p.groups ++ ", \"q\": " ++
        toString ((List.range (c.tab v).nQ).map (c.tab v).q) ++ "}")
      return 0
    | _, _ =>
      IO.eprintln "unknown command"
      return 2
  | _ =>
    IO.eprintln "usage: check11 <code.json> <Z|X> <W> info|input|run <lo> <hi> [step]|jobs|plan <v>"
    return 2
