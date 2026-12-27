module

public import H28.Join.Combine
public import H28.Finite.Sparse
public import H28.Finite.P799
public import H28.Finite.P979
public import H28.Finite.P997
public import H28.Finite.P898
public import H28.Finite.P889
public import H28.Finite.P988

@[expose] public section

/-!
Relate the single-group scores to the independently checked packed join.
Each terminal band is exactly the list of bit masks of its join rows, in
the same order. Only the six single-group inclusions are used here.
-/

namespace H28.Join
open H28.Finite H28.Occupancy

private theorem countBits_eq (m o n : Nat) :
    countBits m o n = ((List.range n).map (o + ·)).countP m.testBit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countBits,List.range_succ,List.map_append,List.countP_append,ih,
      List.map_singleton,List.countP_singleton]
    cases m.testBit (o+n) <;> rfl

theorem spread_marks (m : Nat) : spread m = Profile.marks m := by
  rw [spread,countBits_eq,countBits_eq,← List.countP_append]
  rfl

theorem weight_width (hs : List Hit) :
    Profile.weight hs + width (mask hs) = 2 * mid hs := by
  rw [width_eq,spread_marks,Profile.weight_eq]

private theorem top_of_included {k a b t : Nat} {xs : List Row}
    (data : Profile.Included k a b t [⟨t,marks xs⟩]) : Top k a b t xs := by
  intro hs path
  have eq := weight_width hs
  by_cases high : t ≤ Profile.weight hs
  · obtain ⟨u,hu,hw,hm⟩ := data hs path high
    rw [List.mem_singleton] at hu
    subst u
    change Profile.weight hs = t at hw
    exact ⟨by omega,fun _ => hm⟩
  · exact ⟨by omega,fun h => by omega⟩

private theorem near_of_included {k a b t : Nat} {xs ys : List Row}
    (data : Profile.Included k a b t [⟨t,marks ys⟩,⟨t+1,marks xs⟩]) :
    Near k a b (t+1) xs ys := by
  intro hs path
  have eq := weight_width hs
  by_cases high : t ≤ Profile.weight hs
  · obtain ⟨u,hu,hw,hm⟩ := data hs path high
    rw [List.mem_cons,List.mem_singleton] at hu
    rcases hu with rfl|rfl
    · change Profile.weight hs = t at hw
      exact ⟨by omega,fun h => by omega,fun _ => hm⟩
    · change Profile.weight hs = t+1 at hw
      exact ⟨by omega,fun _ => hm,fun h => by omega⟩
  · exact ⟨by omega,fun h => by omega,fun h => by omega⟩

-- The longest concrete list comparison here has 222 entries.
set_option maxRecDepth 8192 in
theorem coverage : Coverage := by
  constructor
  · apply top_of_included
    exact Profile.P799.included
  · apply top_of_included
    exact Profile.P979.included
  · apply top_of_included
    exact Profile.P997.included
  · apply near_of_included (t:=23)
    exact Profile.P898.included
  · apply near_of_included (t:=23)
    exact Profile.P889.included
  · apply near_of_included (t:=29)
    exact Profile.P988.included

theorem real_exact : IsGreatest H28.Possible 63 := real_of_coverage coverage

end H28.Join
