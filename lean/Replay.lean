module

public import Lean.Replay
public import Lean.Util.CollectAxioms
public import Lean.Util.Path

@[expose] public section

/-!
Independent readback. Import compiled declarations as data only. Starting with the requested
theorems, take the complete dependency closure, including constructor blocks of inductives.
Send these declarations to the Lean kernel again, starting with an empty environment.
Require the target constants to be theorems and allow only the three standard axioms.
-/

open Lean

namespace H28Replay

abbrev Entries := Std.HashMap Name ConstantInfo

partial def visit (source : Environment) (key : Name) : StateT Entries IO Unit := do
  if (← get).contains key then return
  let some info := source.find? key
    | throw <| IO.userError s!"unresolved dependency {key}"
  if info.isUnsafe || info.isPartial then
    throw <| IO.userError s!"unsupported unsafe or partial dependency {key}"
  if info.isAxiom && ![`propext, `Classical.choice, `Quot.sound].contains key then
    throw <| IO.userError s!"unexpected axiom {key}"
  modify (·.insert key info)
  for name in info.getUsedConstantsAsSet do
    visit source name
  match info with
  | .inductInfo val =>
    for name in val.all ++ val.ctors do visit source name
  | .ctorInfo val => visit source val.induct
  | .recInfo val =>
    for name in val.all do visit source name
  | _ => pure ()

def replay (modName : Name) (roots : List Name) : IO Unit := do
  let source ← importModules #[{module := modName}] {} (trustLevel := 0)
  for key in roots do
    unless (source.find? key).any (·.isTheorem) do
      throw <| IO.userError s!"not a theorem {key}"
  let (_, constants) ← (roots.forM (visit source)).run {}
  IO.println s!"Kernel replay from an empty environment, {constants.size} declarations"
  -- Lean's elaborator indexes *unqualified* private names in a per-file trie.
  -- Replay in the original module order, keeping exactly the checked kernel
  -- environment and starting a fresh elaborator trie at each file boundary.
  let mut groups : Array Entries := Array.replicate source.header.moduleNames.size {}
  for (name, info) in constants do
    let some idx := source.getModuleIdxFor? name
      | throw <| IO.userError s!"no source module for {name}"
    groups := groups.modify idx.toNat (·.insert name info)
  let mut checked ← mkEmptyEnvironment 0
  let mut total := 0
  for group in groups do
    if !group.isEmpty then
      let next ← Kernel.Environment.replay group checked.toKernelEnv
      checked := Environment.ofKernelEnv next
      total := total + group.size
  unless total == constants.size do
    throw <| IO.userError "missing declarations in module partition"
  for (name, _) in constants do
    unless checked.contains name do
      throw <| IO.userError s!"missing checked declaration {name}"
  for key in roots do
    unless (checked.find? key).any (·.isTheorem) do
      throw <| IO.userError s!"theorem missing after replay {key}"
    let (_, deps) ← (visit checked key).run {}
    let axs := deps.toList.filterMap fun (n, v) => if v.isAxiom then some n else none
    IO.println s!"verified {key}  axioms {axs.toArray}"

end H28Replay

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | modName :: name :: more =>
    H28Replay.replay modName.toName ((name :: more).map String.toName)
  | _ => throw <| IO.userError "usage: lake env lean --run Replay.lean Module Theorem [Theorem ...]"
