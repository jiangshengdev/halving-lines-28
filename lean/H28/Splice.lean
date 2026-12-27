module

public import H28.Prior

@[expose] public section

/-! The three directed legs A, mirror B, C join in a single orientation.
Every swap in the joined sequence is oriented according to the start of A. -/
namespace H28
open Finset
noncomputable section
open scoped Classical

variable {α : Type} {s : Finset α} {x y : α} {t : Nat}

namespace Leg
variable (D : Leg s)

/-- Shift by half a period, reversing the positions while preserving time. -/
def mirror : Leg s :=
  ⟨D.w,D.a+D.w.L,D.b+D.w.L,Nat.add_le_add_right D.ab _,
    Nat.add_le_add_right D.short _,D.back⟩

@[simp] theorem mirror_len : D.mirror.len = D.len := by
  simp only [len,mirror]
  omega

theorem mirror_stamp (ht : t ≤ D.len) : D.mirror.stamp t = D.stamp t + D.w.L := by
  unfold len at ht
  simp only [stamp,mirror]
  rcases Bool.eq_false_or_eq_true D.back with e|e <;> simp [e] <;> omega

theorem mirror_R (ht : t ≤ D.len) : D.mirror.R t x y ↔ D.R t y x := by
  unfold R
  rw [D.mirror_stamp ht]
  exact D.w.antipode _ _ _

theorem mirror_step : D.mirror.step t x y ↔ D.step t y x := by
  unfold step
  rw [D.mirror_len]
  exact and_congr_right fun h => and_congr (D.mirror_R h.le) (D.mirror_R h)

theorem mirror_meets : D.mirror.meets x y ↔ D.meets x y := by
  unfold meets
  simp only [D.mirror_step,or_comm]

end Leg

namespace Chain
variable {A B C : Leg s} (K : Chain A B C)
include K

theorem seam₁ : A.finish x y ↔ B.mirror.start x y :=
  (K.ab x y).trans (B.mirror_R (Nat.zero_le _)).symm

theorem seam₂ : B.mirror.finish x y ↔ C.start x y := by
  unfold Leg.finish
  rw [B.mirror_len,B.mirror_R le_rfl]
  exact K.bc y x

theorem rise₁ (e : B.mirror.step t x y) : A.start x y := by
  have m : B.meets x y := B.mirror_meets.mp ⟨t,.inl e⟩
  have n : ¬A.meets x y := (K.rot.one m).2
  exact (A.no_meet n le_rfl).mp (K.seam₁.mpr (B.mirror.before e (Nat.zero_le _)))

theorem rise₂ (e : C.step t x y) : A.start x y :=
  (K.ca y x).mp (C.after e e.1 le_rfl)

theorem opposite {U : Finset α} (sub : U ⊆ s) (hx : x ∈ U) :
    A.prior U 0 x + C.prior U C.len x + 1 = U.card := by
  have eq : U.filter (fun z => ¬ A.start z x) = insert x (U.filter fun z => C.finish z x) := by
    ext z
    rw [mem_filter,mem_insert,mem_filter,K.ca z x]
    constructor
    · rintro ⟨m,n⟩
      by_cases h : z = x
      · exact .inl h
      exact .inr ⟨m,(A.total 0 (sub m) (sub hx) h).resolve_left n⟩
    · rintro (rfl | ⟨m,q⟩)
      · exact ⟨hx,fun r => A.ne r rfl⟩
      · exact ⟨m,A.asymm q⟩
  have no : x ∉ U.filter (fun z => C.finish z x) := fun m => C.ne (mem_filter.mp m).2 rfl
  have h := card_filter_add_card_filter_not (s:=U) (fun z => A.start z x)
  rw [eq,card_insert_of_notMem no] at h
  exact (Nat.add_assoc _ _ _).trans h

end Chain
end
end H28
