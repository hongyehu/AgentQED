/-
Executable `check24r`: evaluates the relabelling test `relabelOK` of `Check24RDef.lean`.

  check24r FILE FILE2 PIFILE
        FILE the original code file `f`, FILE2 the relabelled file, PIFILE the permutation
        (new label x ↦ old label pi[x], whitespace separated).  Prints one JSON line with
        `relabelOK f FILE2.hx FILE2.hz pi` and the two qubit numbers (the theorem
        `check24_relabel` is about the file `⟨f.n, FILE2.hx, FILE2.hz⟩`, so `n2 = n` is required).
-/
import Lean.Data.Json
import QEDVerify.Check24RDef

open QEDVerify.Check06 QEDVerify.Check24

def parseCode (s : String) : Except String CodeFile := do
  let j ← Lean.Json.parse s
  let n ← j.getObjValAs? Nat "n"
  let hx ← j.getObjValAs? (List (List Nat)) "hx"
  let hz ← j.getObjValAs? (List (List Nat)) "hz"
  return ⟨n, hx, hz⟩

def readNats (path : String) : IO (List Nat) := do
  let c ← IO.FS.readFile (System.FilePath.mk path)
  let cs : List Char := c.toList.map (fun ch => if ch.isDigit then ch else ' ')
  return ((String.ofList cs).splitOn " ").filterMap (fun l => l.toNat?)

def main (args : List String) : IO UInt32 := do
  match args with
  | [file, file2, pifile] =>
    let f ← match parseCode (← IO.FS.readFile file) with
      | .ok f => pure f
      | .error e => do IO.eprintln s!"cannot read {file}: {e}"; return 2
    let f2 ← match parseCode (← IO.FS.readFile file2) with
      | .ok f => pure f
      | .error e => do IO.eprintln s!"cannot read {file2}: {e}"; return 2
    let pi ← readNats pifile
    let t0 ← IO.monoMsNow
    let ok := relabelOK f f2.hx f2.hz pi
    let t1 ← IO.monoMsNow
    IO.println (s!"\{\"relabelOK\": {ok}, \"n\": {f.n}, \"n2\": {f2.n}, \"same_n\": {f.n == f2.n}, " ++
      s!"\"pi_length\": {pi.length}, \"ms\": {t1 - t0}}")
    return (if ok && f.n == f2.n then 0 else 1)
  | _ =>
    IO.eprintln "usage: check24r FILE FILE2 PIFILE"
    return 2
