/-
Executable `check06v2x`: evaluates the sector-exchange test of `Check06v2ExchDef.lean` on a code
file and prints one JSON line.

  check06v2x FILE

`exchangeOK` is the value of `QEDVerify.Check06v2.exchangeOK f` for the parsed file `f`; the other
fields are for the record (`checkInput2` in both sectors, the shape).
-/
import Lean.Data.Json
import QEDVerify.Check06v2ExchDef

open QEDVerify.Check06 QEDVerify.Check06v2

def parseCode (s : String) : Except String CodeFile := do
  let j ← Lean.Json.parse s
  let n ← j.getObjValAs? Nat "n"
  let hx ← j.getObjValAs? (List (List Nat)) "hx"
  let hz ← j.getObjValAs? (List (List Nat)) "hz"
  return ⟨n, hx, hz⟩

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let txt ← IO.FS.readFile file
    let f ← match parseCode txt with
      | .ok f => pure f
      | .error e => do IO.eprintln s!"cannot read {file}: {e}"; return 2
    let t0 ← IO.monoMsNow
    let ok := exchangeOK f
    let sh := shapeOf f Sec.Z
    let inZ := checkInput2 f Sec.Z
    let inX := checkInput2 f Sec.X
    let t1 ← IO.monoMsNow
    IO.println (s!"\{\"exchangeOK\": {ok}, \"n\": {f.n}, \"shape\": [{sh.1}, {sh.2}], " ++
      s!"\"checkInput2_Z\": {inZ}, \"checkInput2_X\": {inX}, \"ms\": {t1 - t0}}")
    return (if ok then 0 else 1)
  | _ =>
    IO.eprintln "usage: check06v2x FILE"
    return 2
