module

public import Lean.Replay
public import Lean.Util.Path

@[expose] public section

/-! An audit of proof structure. This program reads declarations but
neither creates a theorem nor replaces the independent kernel replay. -/
open Lean

namespace Routes

partial def visit (env : Environment) (key : Name) : StateT NameSet IO Unit := do
  if (← get).contains key then return
  let some ci := env.find? key
    | throw <| IO.userError s!"Missing dependency {key}"
  modify (·.insert key)
  for dep in ci.getUsedConstantsAsSet do visit env dep

def check (env : Environment) (root : Name) (required forbidden : List Name) : IO Unit := do
  unless (env.find? root).any (·.isTheorem) do
    throw <| IO.userError s!"Expected a theorem at {root}"
  let (_, seen) ← (visit env root).run {}
  for name in required do
    unless seen.contains name do
      throw <| IO.userError s!"{root} did not use {name}"
  for name in forbidden do
    if seen.contains name then
      throw <| IO.userError s!"{root} also used {name}"
  IO.println s!"{root} uses {required}, omits {forbidden}"

def profiles : List Name :=
  [`H28.Finite.Profile.P799.included,`H28.Finite.Profile.P979.included,
   `H28.Finite.Profile.P997.included,`H28.Finite.Profile.P889.included,
   `H28.Finite.Profile.P898.included,`H28.Finite.Profile.P988.included]

def upstream : List Name :=
  [`H28.Trim.exists_of_size,`H28.Trim.central,`H28.Word.s9,
   `H28.critical_of_large,`H28.Word.pack]

def run (modName : Name) (full : Bool) : IO Unit := do
  let env ← importModules #[{module := modName}] {} (trustLevel := 0)
  let some st := env.find? `H28.halving_lines_28
    | throw <| IO.userError "Expanded statement is absent"
  for name in st.type.getUsedConstants do
    if (`H28).isPrefixOf name then
      throw <| IO.userError s!"Expanded statement still refers to {name}"
  IO.println "The expanded statement contains no constants in namespace H28"
  check env `H28.halving_lines_28
    [`H28.witness_card,`H28.witness_gp,`H28.certified,`H28.witness_count,`H28.witness_lines,
     `H28.mem_affineLines,`H28.line_count,`H28.real_to_word,`H28.word_upper] []
  check env `H28.target [`H28.h28,`H28.lower,`H28.upper] []
  check env `H28.word_upper
    (upstream ++ profiles ++ [`H28.final_lengths,`H28.reduce_critical,
     `H28.Packed.representation,`H28.Finite.terminal])
    [`H28.real_to_word,`H28.lower,`H28.Local.normalized_reduction,`H28.Join.exclusion]
  check env `H28.h28_via_normalized
    (upstream ++ profiles ++ [`H28.real_to_word,`H28.lower,`H28.final_lengths,
     `H28.Local.Run.normalize,`H28.Local.full_projections,`H28.Join.coverage,`H28.Join.exclusion])
    [`H28.reduce_critical,`H28.Packed.representation,`H28.Finite.terminal]
  if full then
    check env `H28.h28_via_307
      (upstream ++ profiles ++ [`H28.real_to_word,`H28.lower,`H28.Local.Run.normalize,
       `H28.Local.free_projections,`H28.Local.full_projections,
       `H28.Finite.Scalar.exclude_free,`H28.Finite.Scalar.exclude_full,
       `H28.Finite.Scalar.all_values,`H28.Finite.terminal])
      [`H28.final_lengths,`H28.reduce_critical,`H28.Local.normalized_reduction,`H28.Join.exclusion]

end Routes

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | [modName] => Routes.run modName.toName false
  | [modName, "--full"] => Routes.run modName.toName true
  | _ => throw <| IO.userError "usage: lake env lean --run audit/Routes.lean Module [--full]"
