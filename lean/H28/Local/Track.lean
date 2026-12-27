module

public import H28.Local.Sorted

@[expose] public section

/-! Exact scores and the seam parameter for a free label. Every hit has
a physical origin, even outside the scoring band. -/
namespace H28.Local
open List Finite
noncomputable section
open scoped Classical

variable {α : Type} {s U : Finset α} {A B C : Leg s}
  {X : Arc A} {Y : Arc B} {Z : Arc C}
  {hs : List Hit} {lo : Nat} {p : Option Nat} {z : α} {h : Hit}

theorem marks_count (es : List (Move α)) (U : Finset α) (second : Bool)
    (P : Nat → Prop) (g : Hit → Bool) (agree : ∀ h, g h = true ↔ P h.g) :
    (marks U second es).countP g = tally (fun x y i => x ∈ U ∧ y ∈ U ∧ P i) es := by
  rw [marks,countP_filterMap,tally]
  congr 1
  funext e
  by_cases m : e.inner U
  · rw [if_pos m]
    simp only [Option.map_some,Option.getD_some,m.1,m.2,true_and]
    exact Bool.eq_iff_iff.mpr ((agree _).trans (decide_eq_true_iff.symm))
  · rw [if_neg m]
    have n : ¬(e.x ∈ U ∧ e.y ∈ U ∧ P e.gate) := fun h => m ⟨h.1,h.2.1⟩
    simp [n]

structure Track (X : Arc A) (Z : Arc C) (U : Finset α) (p : Option Nat)
    (lo : Nat) (hs : List Hit) : Prop where
  path : Finite.Projection U.card A.team.card C.team.card p lo hs
  perm : (log X Z U).Perm hs
  stable : Commute.Stable fullKey (log X Z U) hs

namespace Track

variable (T : Track X Z U p lo hs)
include T

theorem count (P : Nat → Prop) (g : Hit → Bool) (agree : ∀ h, g h = true ↔ P h.g)
    (within : ∀ i, P i → 11 ≤ i ∧ i ≤ 14) :
    hs.countP g = A.internal U P + C.internal U P := by
  rw [← T.perm.countP_eq g,log,countP_append,marks_count _ _ _ P _ agree,
    marks_count _ _ _ P _ agree,X.band_eq _ (fun _ _ i m => within i m.2.2),
    Z.band_eq _ (fun _ _ i m => within i m.2.2)]
  rfl

theorem center : mid hs = A.inside U 13 + C.inside U 13 :=
  T.count (fun i => i = 13) _ (fun _ => beq_iff_eq) (by intros;omega)

theorem score : three hs = A.tri U + C.tri U :=
  T.count band Hit.three (fun _ => decide_eq_true_iff) (fun _ m => ⟨by have := m.1; omega,m.2⟩)

theorem first (m : h ∈ hs) (f : h.second = false) :
    ∃ e ∈ X.events, e.inner U ∧ e.mark U false = h := by
  rcases mem_append.mp (T.perm.mem_iff.mpr m) with m|m
  · exact mem_marks.mp m
  obtain ⟨e,_,_,rfl⟩ := mem_marks.mp m
  contradiction

theorem second (m : h ∈ hs) (f : h.second = true) :
    ∃ e ∈ Z.events, e.inner U ∧ e.mark U true = h := by
  rcases mem_append.mp (T.perm.mem_iff.mpr m) with m|m
  · obtain ⟨e,_,_,rfl⟩ := mem_marks.mp m
    contradiction
  exact mem_marks.mp m

end Track

namespace Cycle
variable (K : Cycle X Y Z)
include K

theorem unrestricted : ∃ hs, Track X Z B.team none 0 hs := by
  obtain ⟨hs,perm,stable,path⟩ := K.project (p:=none) (lo:=0) (fun _ _ _ => Nat.succ_pos _)
    (fun _ _ _ => Nat.succ_pos _) (.inl rfl) (.inl rfl)
  exact ⟨hs,path,perm,stable⟩

theorem restricted (small : X.Small B.team ∧ Z.Small B.team) :
    ∃ hs, Track X Z B.team none 11 hs := by
  obtain ⟨hs,perm,stable,path⟩ := K.project (p:=none) (lo:=11)
    (fun e m h => small.1 e m h.1 h.2) (fun e m h => small.2 e m h.1 h.2)
    (.inl rfl) (.inl rfl)
  exact ⟨hs,path,perm,stable⟩

theorem complementary (mem : z ∈ s) (off : z ∉ B.team) :
    prior B.team X.start z + prior B.team Z.finish z = B.team.card := by
  have r := prior_reverse Z.nd_end (Z.mem_end.mpr mem) off
  rw [K.ca,K.second_side.group] at r
  exact (Nat.add_comm _ _).trans r

theorem free (P : Free A B C z) :
    ∃ hs, Track X Z B.team (some (prior B.team Z.finish z)) 11 hs := by
  obtain ⟨a,b⟩ := K.free_small P
  have c := K.complementary P.member P.nb
  obtain ⟨hs,perm,stable,path⟩ := K.project (p:=some (prior B.team Z.finish z)) (lo:=11)
    (fun e m h => a e m h.1 h.2) (fun e m h => b e m h.1 h.2)
    (.inr ⟨z,X.mem.mpr P.member,(fun h => P.na ((X.members _).mp h)),P.nb,
      show prior B.team X.start z = B.team.card - prior B.team Z.finish z by omega⟩)
    (.inr ⟨z,Z.mem_end.mpr P.member,(fun h => P.nc ((Z.members _).mp h)),P.nb,rfl⟩)
  exact ⟨hs,path,perm,stable⟩

end Cycle

/-- Every chain of 25 labels, with no hypothesis on its critical counts,
admits the physical projection. In particular the claim includes idle legs. -/
theorem projection_of_chain (P : Chain A B C) (n : s.card = 25) :
    ∃ hs, Finite.Projection B.team.card A.team.card C.team.card none 0 hs ∧
      mid hs = A.inside B.team 13 + C.inside B.team 13 ∧ three hs = A.tri B.team + C.tri B.team := by
  obtain ⟨X,Y,Z,K⟩ := realize P n
  obtain ⟨hs,h⟩ := K.unrestricted
  exact ⟨hs,h.path,h.center,h.score⟩

end
end H28.Local
