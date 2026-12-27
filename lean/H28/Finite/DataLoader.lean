module

public meta import Lean.Elab.Term

@[expose] public section

/-! Read an untrusted, little-endian numeral. The output term consists of
a balanced sum of shifted natural number literals. Keeping each literal within
4096 bits of payload (at most 512 bytes) avoids quadratic decimal conversion
for multi-megabit numerals in the proof export. This elaborator carries no proof obligations
and has no role in the stand-alone replay of theorems by the Lean kernel. -/
set_option autoImplicit false
namespace H28.Finite.Input
open Lean Elab Term

private meta def readLE (bytes : ByteArray) (start n : Nat) : Nat := Id.run do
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

private meta def asTerm (bytes : ByteArray) : Expr := Id.run do
  let mut level := #[]
  for block in [:((bytes.size + 511) / 512)] do
    let lo := block * 512
    let n := min 512 (bytes.size - lo)
    level := level.push (mkRawNatLit (readLE bytes lo n))
  let mut bits := 4096
  for _ in [:bytes.size.log2+1] do
    if level.size ≤ 1 then break
    let mut next := #[]
    for i in [:(level.size+1)/2] do
      let lo := level[2*i]!
      if let some hi := level[2*i+1]? then
        let shifted := mkApp2 (mkConst ``Nat.shiftLeft) hi (mkRawNatLit bits)
        next := next.push (mkApp2 (mkConst ``Nat.add) lo shifted)
      else
        next := next.push lo
    level := next
    bits := 2*bits
  return level[0]?.getD (mkRawNatLit 0)

elab "readLE% " path:str : term => do
  let parent := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := parent / path.getString
  let bytes ← IO.FS.readBinFile file
  return asTerm bytes

end H28.Finite.Input
