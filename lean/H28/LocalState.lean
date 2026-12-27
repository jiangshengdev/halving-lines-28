module

public import H28.Prior
public import H28.Commute

@[expose] public section

/-! A leg restricted to a group of labels. Slots are indexed from zero, and
the state is extended by zero outside the occupied slots. An internal
exchange acts on adjacent local slots. Every other tick preserves the state. -/

namespace H28.Leg
open Finset
noncomputable section
open scoped Classical

variable {α : Type} {s : Finset α} (D : Leg s) {U : Finset α} {x y : α} {t : Nat}

def state (U : Finset α) (lab : α → Nat) (t : Nat) : Nat → Nat :=
  fun i => if h : ∃ x ∈ U, D.prior U t x = i then lab h.choose else 0

theorem state_at (sub : U ⊆ s) (hx : x ∈ U) (lab : α → Nat) (t : Nat) :
    D.state U lab t (D.prior U t x) = lab x := by
  have h : ∃ y ∈ U, D.prior U t y = D.prior U t x := ⟨x,hx,rfl⟩
  unfold state
  rw [dif_pos h]
  exact congrArg lab (D.prior_inj sub t h.choose_spec.1 hx h.choose_spec.2)

theorem state_ge (sub : U ⊆ s) (lab : α → Nat) (t : Nat) {i : Nat} (hi : U.card ≤ i) :
    D.state U lab t i = 0 := by
  unfold state
  apply dif_neg
  intro h
  have m : i ∈ U.image (D.prior U t) := mem_image.mpr h
  rw [D.prior_image sub, mem_range] at m
  exact Nat.not_lt.mpr hi m

private theorem state_fixed (sub : U ⊆ s) (lab : α → Nat) (t i : Nat)
    (fixed : ∀ x ∈ U, D.prior U t x = i → D.prior U (t+1) x = i) :
    D.state U lab (t+1) i = D.state U lab t i := by
  by_cases hi : U.card ≤ i
  · rw [D.state_ge sub lab _ hi,D.state_ge sub lab _ hi]
  have m : i ∈ U.image (D.prior U t) := by
    rw [D.prior_image sub,mem_range]
    omega
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  have a := D.state_at sub hx lab (t+1)
  rw [fixed x hx rfl] at a
  exact a.trans (D.state_at sub hx lab t).symm

theorem state_eq (sub : U ⊆ s) (lab : α → Nat) (ht : t < D.len)
    (off : ¬∃ x y, D.step t x y ∧ x ∈ U ∧ y ∈ U) :
    D.state U lab (t+1) = D.state U lab t := by
  funext i
  apply D.state_fixed sub lab
  rintro x hx rfl
  apply congrArg Finset.card
  apply filter_congr
  intro y hy
  constructor
  · intro r
    refine (D.total t (sub hy) (sub hx) (D.ne r)).resolve_right ?_
    exact fun q => off ⟨x,y,⟨ht,q,r⟩,hx,hy⟩
  · intro r
    refine (D.total (t+1) (sub hy) (sub hx) (D.ne r)).resolve_right ?_
    exact fun q => off ⟨y,x,⟨ht,r,q⟩,hy,hx⟩

private theorem internal_front (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) (k : Nat) :
    D.front U k (t+1) = D.front U k t := by
  have h := D.front_step e U k
  simp only [hx,hy,true_and] at h
  omega

theorem prior_exchange (sub : U ⊆ s) (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    D.prior U t y = D.prior U t x + 1 ∧ D.prior U (t+1) x = D.prior U t y ∧
      D.prior U (t+1) y = D.prior U t x := by
  obtain ⟨a,b,c⟩ := D.exchange e
  rw [D.prior_eq sub (sub hx),D.prior_eq sub (sub hy),
    D.prior_eq sub (sub hx),D.prior_eq sub (sub hy),a,b,c,
    D.internal_front e hx hy,D.internal_front e hx hy]
  exact ⟨D.inc_front sub hx _ rfl,rfl,rfl⟩

theorem state_step (sub : U ⊆ s) (lab : α → Nat) (e : D.step t x y)
    (hx : x ∈ U) (hy : y ∈ U) (rise : lab x < lab y) :
    let i := D.prior U t y
    1 ≤ i ∧ i < U.card ∧ D.state U lab t (i-1) < D.state U lab t i ∧
      D.state U lab (t+1) = Commute.swap i (D.state U lab t) := by
  obtain ⟨a,b,c⟩ := D.prior_exchange sub e hx hy
  have left : D.prior U t y - 1 = D.prior U t x := by omega
  refine ⟨by omega,D.prior_bound hy t,?_,?_⟩
  · rw [left,D.state_at sub hx,D.state_at sub hy]
    exact rise
  funext j
  unfold Commute.swap
  split
  · next l =>
      rw [l,left,← c,D.state_at sub hy,D.state_at sub hy]
  · next l =>
      split
      · next r =>
          rw [r,left,← b,D.state_at sub hx,D.state_at sub hx]
      · next r =>
          apply D.state_fixed sub lab
          intro z hz h
          have zx : z ≠ x := by rintro rfl;omega
          have zy : z ≠ y := by rintro rfl;omega
          rw [D.prior_eq sub (sub hz),D.unchanged e zx zy,D.internal_front e hx hy,
            ← D.prior_eq sub (sub hz),h]

end
end H28.Leg
