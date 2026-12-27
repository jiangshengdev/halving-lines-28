module

public import H28.LocalState
public import H28.Splice
public import H28.Finite.Model

@[expose] public section

/-! Extract exactly the internal exchanges, retaining an arbitrary gate annotation.
Every emitted letter has a source transition. Counts and start/end states are preserved. -/
namespace H28
open Finset Finite
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {U : Finset α} {x y : α} {t : Nat}

@[simp] theorem mid_append (as bs : List Hit) : mid (as ++ bs) = mid as + mid bs :=
  List.countP_append

theorem mid_cons (a : Hit) (hs : List Hit) : mid (a::hs) = mid hs + hit (a.g = 13) := by
  unfold mid
  rw [List.countP_cons]
  by_cases eq : a.g = 13 <;> simp [eq,hit]

theorem mid_one (a : Hit) : mid [a] = hit (a.g = 13) := by
  rw [mid_cons,show mid [] = 0 by rfl,Nat.zero_add]

namespace Leg
variable (D : Leg s)

def produced (U : Finset α) (emit : Nat → α → Hit) (h : Hit) :=
    ∃ t x y, D.step t x y ∧ x ∈ U ∧ y ∈ U ∧ h = emit t y

def tally (U : Finset α) (emit : Nat → α → Hit) (t : Nat) :=
    hit (∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U ∧ (emit t y).g=13)

theorem tally_step (emit : Nat → α → Hit) (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    D.tally U emit t = hit ((emit t y).g = 13) := by
  apply hit_ext
  refine ⟨?_,fun q => ⟨x,y,e,hx,hy,q⟩⟩
  rintro ⟨u,v,d,_,_,h⟩
  rw [(D.single e d).2]
  exact h

theorem tally_eq (U : Finset α) (emit : Nat → α → Hit)
    (agree : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U → ((emit t y).g=13 ↔ D.rank t y=13)) :
    span 0 D.len (D.tally U emit) = D.inside U 13 := by
  apply span.ext (Nat.zero_le _)
  intro t _ _
  apply hit_ext
  exact ⟨fun ⟨x,y,e,hx,hy,c⟩ => ⟨x,y,e,hx,hy,(agree e hx hy).mp c⟩,
    fun ⟨x,y,e,hx,hy,c⟩ => ⟨x,y,e,hx,hy,(agree e hx hy).mpr c⟩⟩

structure Written (U : Finset α) (lab : α → Nat) (emit : Nat → α → Hit)
    (R : Hit → Hit → Prop) (t : Nat) (hs : List Hit) : Prop where
  path : Commute.Walk U.card Hit.i (D.state U lab 0) hs (D.state U lab t)
  order : hs.Pairwise R
  count : mid hs = span 0 t (D.tally U emit)
  source : ∀ h ∈ hs, ∃ j x y, j<t ∧ D.step j x y ∧ x ∈ U ∧ y ∈ U ∧ h = emit j y

theorem extract (sub : U ⊆ s) (lab : α → Nat) (emit : Nat → α → Hit) (R : Hit → Hit → Prop)
    (rise : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U → lab x < lab y)
    (slot : ∀ {t x y}, D.step t x y → x ∈ U → y ∈ U → (emit t y).i = D.prior U t y)
    (order : ∀ {t x y j v z}, D.step t x y → x ∈ U → y ∈ U →
        D.step j v z → v ∈ U → z ∈ U → t < j → R (emit t y) (emit j z)) :
    ∃ hs, D.Written U lab emit R D.len hs := by
  refine along (Nat.zero_le D.len) (fun t => ∃ hs, D.Written U lab emit R t hs)
    ⟨[],.nil,.nil,by rw [span.same];rfl,by simp⟩ ?_
  rintro t _ ht ⟨hs,w⟩
  by_cases picked : ∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U
  · obtain ⟨x,y,e,hx,hy⟩ := picked
    have a := D.state_step sub lab e hx hy (rise e hx hy)
    have last : Commute.Walk U.card Hit.i (D.state U lab t) [emit t y] (D.state U lab (t+1)) := by
      rw [a.2.2.2]
      apply Commute.Walk.cons
      · rw [slot e hx hy];exact a.1
      · rw [slot e hx hy];exact a.2.1
      · rw [slot e hx hy];exact a.2.2.1
      · rw [slot e hx hy];exact .nil
    refine ⟨hs++[emit t y],w.path.append last,List.pairwise_append.mpr
      ⟨w.order,List.pairwise_singleton _ _,?_⟩,?_,?_⟩
    · intro p hp q hq
      obtain ⟨j,u,v,jt,d,hu,hv,rfl⟩ := w.source p hp
      rw [List.mem_singleton.mp hq]
      exact order d hu hv e hx hy jt
    · rw [mid_append,mid_one,w.count,span.succ (Nat.zero_le t),D.tally_step emit e hx hy]
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · obtain ⟨j,u,v,jt,d,hu,hv,eq⟩ := w.source p h
        exact ⟨j,u,v,by omega,d,hu,hv,eq⟩
      · exact ⟨t,x,y,by omega,e,hx,hy,List.mem_singleton.mp h⟩
  · refine ⟨hs,?_,w.order,?_,?_⟩
    · rw [D.state_eq sub lab ht picked]
      exact w.path
    · have off : D.tally U emit t = 0 :=
        hit_no fun ⟨x,y,e,hx,hy,_⟩ => picked ⟨x,y,e,hx,hy⟩
      rw [span.succ (Nat.zero_le _),off,Nat.add_zero,w.count]
    · intro p hp
      obtain ⟨j,u,v,jt,d,hu,hv,eq⟩ := w.source p hp
      exact ⟨j,u,v,by omega,d,hu,hv,eq⟩

theorem state_join {E : Leg s} (sub : U ⊆ s) (lab : α → Nat)
    (eq : ∀ x y, D.finish x y ↔ E.start x y) :
    D.state U lab D.len = E.state U lab 0 := by
  funext i
  by_cases hi : i < U.card
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp ((D.prior_image sub D.len).symm ▸ mem_range.mpr hi :
      i ∈ U.image (D.prior U D.len))
    have e : D.prior U D.len x = E.prior U 0 x :=
      congrArg Finset.card (filter_congr fun z _ => eq z x)
    rw [D.state_at sub hx,e,E.state_at sub hx]
  · rw [D.state_ge sub lab _ (Nat.le_of_not_lt hi),E.state_ge sub lab _ (Nat.le_of_not_lt hi)]

theorem state_first (sub : U ⊆ s) (i : Nat) (hi : i < U.card) :
    D.state U (D.prior U 0) 0 i = i := by
  have m : i ∈ U.image (D.prior U 0) := by rw [D.prior_image sub]; exact mem_range.mpr hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  exact D.state_at sub hx _ _

end Leg

theorem Chain.state_last {A B C : Leg s} (K : Chain A B C) (sub : U ⊆ s)
    (i : Nat) (hi : i < U.card) :
    C.state U (A.prior U 0) C.len i = U.card-1-i := by
  have m : i ∈ U.image (C.prior U C.len) := by rw [C.prior_image sub]; exact mem_range.mpr hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  rw [C.state_at sub hx]
  have := K.opposite sub hx
  omega

end
end H28
