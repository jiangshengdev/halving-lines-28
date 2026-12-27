module

public import H28.Leg

@[expose] public section

namespace H28
open Finset
noncomputable section
open scoped Classical

theorem hit_pos {P : Prop} : 0 < hit P ↔ P := by
  by_cases p : P <;> simp [p,hit]

theorem hit_iff {P : Prop} : hit P = 1 ↔ P := by
  by_cases p : P <;> simp [p,hit]

namespace Leg
variable {α : Type} {s : Finset α} (D : Leg s) {t j : Nat} {x y : α}

def atom (F : α → α → Nat → Prop) (t : Nat) :=
  hit (∃ x y, D.step t x y ∧ F x y (D.rank t y))
def mass (F : α → α → Nat → Prop) := span 0 D.len (D.atom F)
def edges (F : α → α → Nat → Prop) :=
  (s ×ˢ s).filter fun p => ∃ t, D.step t p.1 p.2 ∧ F p.1 p.2 (D.rank t p.2)
def count (P : Nat → Prop) := D.mass (fun _ _ g => P g)
def gate (i : Nat) := D.count (fun g => g=i)
def internal (U : Finset α) (P : Nat → Prop) :=
  D.mass (fun x y g => x ∈ U ∧ y ∈ U ∧ P g)
def swaps (U : Finset α) (P : Nat → Prop) :=
  D.edges (fun x y g => x ∈ U ∧ y ∈ U ∧ P g)

theorem atom_step (e : D.step t x y) (F : α → α → Nat → Prop) :
    D.atom F t = hit (F x y (D.rank t y)) := by
  refine hit_ext ⟨?_,fun a => ⟨x,y,e,a⟩⟩
  rintro ⟨u,v,d,h⟩
  obtain ⟨rfl,rfl⟩ := D.single e d
  exact h

theorem atom_idle (h : ¬∃ x y, D.step t x y) (F : α → α → Nat → Prop) :
    D.atom F t = 0 := hit_no fun ⟨x,y,e,_⟩ => h ⟨x,y,e⟩

theorem mass_mono {F G : α → α → Nat → Prop}
    (h : ∀ {t x y}, D.step t x y → F x y (D.rank t y) → G x y (D.rank t y)) :
    D.mass F ≤ D.mass G := by
  apply span.mono (Nat.zero_le _)
  intro t _ _
  exact hit_mono (fun ⟨x,y,e,a⟩ => ⟨x,y,e,h e a⟩)

theorem mass_ext {F G : α → α → Nat → Prop}
    (h : ∀ {t x y}, D.step t x y → (F x y (D.rank t y) ↔ G x y (D.rank t y))) :
    D.mass F = D.mass G :=
  le_antisymm (D.mass_mono fun e => (h e).mp) (D.mass_mono fun e => (h e).mpr)

theorem mass_split (F : α → α → Nat → Prop) (P : α → α → Nat → Prop) :
    D.mass F = D.mass (fun x y g => F x y g ∧ P x y g) +
      D.mass (fun x y g => F x y g ∧ ¬P x y g) := by
  unfold mass
  rw [← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  by_cases h : ∃ x y, D.step t x y
  · obtain ⟨x,y,e⟩ := h
    rw [D.atom_step e,D.atom_step e,D.atom_step e]
    by_cases p : P x y (D.rank t y) <;> simp [p, hit]
  · simp only [D.atom_idle h,Nat.add_zero]

theorem mass_pos {F : α → α → Nat → Prop} :
    0 < D.mass F ↔ ∃ t x y, D.step t x y ∧ F x y (D.rank t y) := by
  rw [mass,span.positive_iff (Nat.zero_le _)]
  constructor
  · rintro ⟨t,_,_,p⟩
    exact ⟨t,hit_pos.mp p⟩
  · rintro ⟨t,x,y,e,p⟩
    exact ⟨t,Nat.zero_le _,e.1,hit_pos.mpr ⟨x,y,e,p⟩⟩

theorem same_gate (e : D.step t x y) : D.rev.rank (D.len-1-t) x = D.rank t y := by
  have := e.1
  rw [D.rev_rank (by omega),show D.len-(D.len-1-t)=t+1 by omega,
    (D.exchange e).2.1,(D.exchange e).1]

theorem mass_rev (F : α → α → Nat → Prop) :
    D.rev.mass F = D.mass (fun x y g => F y x g) := by
  symm
  apply span.reverse
  intro t ht
  by_cases h : ∃ x y, D.step t x y
  · obtain ⟨x,y,e⟩ := h
    rw [D.atom_step e,D.rev.atom_step (D.back_step e),D.same_gate e]
  · have none : ¬ ∃ x y, D.rev.step (D.len-1-t) x y := by
      rintro ⟨x,y,d⟩
      rw [D.rev_step (by omega),show D.len-1-(D.len-1-t)=t by omega] at d
      exact h ⟨y,x,d⟩
    rw [D.atom_idle h,D.rev.atom_idle none]

@[simp] theorem count_rev (P : Nat → Prop) : D.rev.count P = D.count P := D.mass_rev _

@[simp] theorem gate_rev (i : Nat) : D.rev.gate i = D.gate i := D.count_rev _

@[simp] theorem internal_rev (U : Finset α) (P : Nat → Prop) :
    D.rev.internal U P = D.internal U P := by
  unfold internal
  rw [D.mass_rev]
  apply D.mass_ext
  intro t x y _
  exact and_left_comm

theorem mass_forward (h : D.back = false) (F : α → α → Nat → Prop) :
    D.mass F = span D.a D.b (D.w.score F) := by
  rw [span.to_zero D.ab]
  apply span.ext (Nat.zero_le D.len)
  intro t _ ht
  apply hit_ext
  simp only [D.forward_step h ht,rank,D.forward_stamp h]

theorem meets_charge (x y : α) :
    hit (D.meets x y) ≤ D.mass (fun u v _ => (x=u ∧ y=v) ∨ (x=v ∧ y=u)) := by
  by_cases h : D.meets x y
  · rw [hit_yes h]
    apply Nat.succ_le_of_lt
    apply D.mass_pos.mpr
    obtain ⟨t,e|e⟩ := h
    · exact ⟨t,x,y,e,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨t,y,x,e,.inr ⟨rfl,rfl⟩⟩
  · rw [hit_no h]; omega

@[simp] theorem mem_edges {F : α → α → Nat → Prop} {p : α × α} :
    p ∈ D.edges F ↔ ∃ t, D.step t p.1 p.2 ∧ F p.1 p.2 (D.rank t p.2) := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨t,e,h⟩
  exact mem_filter.mpr ⟨mem_product.mpr (D.domain e.2.1),t,e,h⟩

theorem mass_card (F : α → α → Nat → Prop) : D.mass F = (D.edges F).card := by
  let times := (range D.len).filter fun t => ∃ x y, D.step t x y ∧ F x y (D.rank t y)
  have eq : D.mass F = times.card := span_filter _ _
  rw [eq]
  symm
  have found : ∀ p ∈ D.edges F, ∃ t, D.step t p.1 p.2 ∧ F p.1 p.2 (D.rank t p.2) :=
    fun _ h => D.mem_edges.mp h
  apply card_bij (fun p hp => Classical.choose (found p hp))
  · intro p hp
    obtain ⟨e,h⟩ := Classical.choose_spec (found p hp)
    exact mem_filter.mpr ⟨mem_range.mpr e.1,p.1,p.2,e,h⟩
  · intro p hp q hq eq
    have a := (Classical.choose_spec (found p hp)).1
    have b := (Classical.choose_spec (found q hq)).1
    rw [eq] at a
    exact Prod.ext (D.single a b).1 (D.single a b).2
  · intro t ht
    obtain ⟨_,x,y,e,h⟩ := mem_filter.mp ht
    have hxy : (x,y) ∈ D.edges F := D.mem_edges.mpr ⟨t,e,h⟩
    exact ⟨(x,y),hxy,D.unique (Classical.choose_spec (found (x,y) hxy)).1 e⟩

theorem internal_card (U : Finset α) (P : Nat → Prop) :
    D.internal U P = (D.swaps U P).card := D.mass_card _

@[simp] theorem mem_swaps {U : Finset α} {P : Nat → Prop} {p : α × α} :
    p ∈ D.swaps U P ↔ p.1 ∈ U ∧ p.2 ∈ U ∧ ∃ t, D.step t p.1 p.2 ∧ P (D.rank t p.2) := by
  rw [swaps,D.mem_edges]
  exact ⟨fun ⟨t,e,a,b,h⟩ => ⟨a,b,t,e,h⟩,fun ⟨a,b,t,e,h⟩ => ⟨t,e,a,b,h⟩⟩

end Leg
end
end H28
