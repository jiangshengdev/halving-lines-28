module

public import H28.Local.Full
public import H28.Reduction

@[expose] public section

/-! Close the general reduction using the unmodified physical columns.
This path uses the same finite obligation and length reduction as the
lead proof. It takes the projection, scores and conflicts from FullCover. -/
namespace H28.Local
open Finite

theorem normalized_reduction {α : Type} {s : Finset α} {w : Sweep s} {W : Window w.L}
    (bad : Critical w W) :
    ∃ (a b c : Nat) (p q r : List Hit),
      ((a = 7 ∧ b = 9 ∧ c = 9) ∨ (a = 8 ∧ b = 8 ∧ c = 9)) ∧
      FullCover a b c p q r := by
  obtain ⟨A,B,C,P,sizes⟩ := final_lengths (w.pack W bad)
  obtain ⟨p,q,r,cover⟩ := full_projections P
  exact ⟨_,_,_,p,q,r,sizes,cover⟩

theorem normalized_exclusion (excl : FiniteExclusion) {α : Type} {s : Finset α}
    (w : Sweep s) (W : Window w.L) : ¬ Critical w W := by
  intro bad
  obtain ⟨a,b,c,p,q,r,sizes,t⟩ := normalized_reduction bad
  exact excl a b c p q r sizes t.first t.second t.third t.middle t.cellA t.cellB t.cellC

theorem normalized_target (excl : FiniteExclusion) : IsGreatest Possible 63 :=
  target_of_no_critical (normalized_exclusion excl)

end H28.Local
