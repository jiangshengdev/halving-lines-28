import Lean.Elab.Term

/-! Read an untrusted, little-endian numeral. The output term consists of
a single natural number literal. This elaborator carries no proof obligations
and has no role in the stand-alone replay of theorems by the Lean kernel. -/
set_option autoImplicit false
namespace H28.Finite.Input
open Lean Elab Term

private def readLE (bytes : ByteArray) (start n : Nat) : Nat := Id.run do
  let mut level := #[]
  for block in [:((n+63)/64)] do
    let lo := block*64
    let hi := min (lo+64) n
    let mut acc := 0
    for j in [0:(hi-lo)] do
      acc := acc * 256 + bytes[start+hi-1-j]!.toNat
    level := level.push acc
  let mut bits := 512
  for _ in [:n.log2+1] do
    if level.size ≤ 1 then break
    let mut next := #[]
    for i in [:((level.size+1)/2)] do
      next := next.push (level[2*i]! + (level[2*i+1]?.getD 0 <<< bits))
    level := next
    bits := 2*bits
  return level[0]?.getD 0

elab "readLE% " path:str : term => do
  let parent := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := parent / path.getString
  let bytes ← IO.FS.readBinFile file
  return mkRawNatLit (readLE bytes 0 bytes.size)

end H28.Finite.Input
