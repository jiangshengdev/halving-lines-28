module

public import H28.Lengths
public import H28.GateSplit

@[expose] public section

/-! The number of predecessors in a group gives its zero-based position.
An outsider also has a predecessor count, without occupying a group position. -/
namespace H28.Leg
open Finset
noncomputable section
open scoped Classical

variable {α : Type} {s : Finset α} (D : Leg s) {U : Finset α}

theorem prior_bound {x : α} (hx : x ∈ U) (t : Nat) : D.prior U t x < U.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => D.ne (mem_filter.mp (h hx)).2 rfl⟩

theorem prior_lt {x y : α} (hx : x ∈ U) {t : Nat} (r : D.R t x y) :
    D.prior U t x < D.prior U t y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨m,q⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,D.trans q r⟩
  · intro h
    exact D.ne (mem_filter.mp (h (mem_filter.mpr ⟨hx,r⟩))).2 rfl

theorem prior_cmp (sub : U ⊆ s) {x y : α} (hx : x ∈ U) (hy : y ∈ U) {t : Nat} :
    D.prior U t x < D.prior U t y ↔ D.R t x y := by
  refine ⟨fun h => ?_,D.prior_lt hx⟩
  have ne : x ≠ y := fun e => Nat.ne_of_lt h (congrArg (D.prior U t) e)
  exact (D.total t (sub hx) (sub hy) ne).resolve_right fun q => Nat.lt_asymm h (D.prior_lt hy q)

theorem prior_inj (sub : U ⊆ s) (t : Nat) : Set.InjOn (D.prior U t) ↑U := by
  intro x hx y hy eq
  by_contra ne
  rcases D.total t (sub hx) (sub hy) ne with r | r
  · exact Nat.ne_of_lt (D.prior_lt hx r) eq
  · exact Nat.ne_of_lt (D.prior_lt hy r) eq.symm

theorem prior_image (sub : U ⊆ s) (t : Nat) :
    U.image (D.prior U t) = range U.card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (D.prior_bound hx t)
  · rw [card_range,card_image_of_injOn (D.prior_inj sub t)]

theorem prior_high (sub : U ⊆ s) (j : Nat) :
    (U.filter fun y => j < D.prior U 0 y).card = U.card-(j+1) := by
  rw [← card_range (U.card-(j+1))]
  apply card_bij (fun y _ => D.prior U 0 y - (j+1))
  · intro y hy
    obtain ⟨m,h⟩ := mem_filter.mp hy
    have := D.prior_bound m 0
    exact mem_range.mpr (by omega)
  · intro x hx y hy eq
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,d⟩ := mem_filter.mp hy
    exact D.prior_inj sub 0 a c (by omega)
  · intro i hi
    have l := mem_range.mp hi
    have h : i+(j+1) ∈ U.image (D.prior U 0) := by
      rw [D.prior_image sub]
      exact mem_range.mpr (by omega)
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    exact ⟨x,mem_filter.mpr ⟨hx,by omega⟩,by omega⟩

private theorem sum_sub_range (n j : Nat) :
    (∑ i ∈ range n, (i-j)) = Lengths.pairs (n-j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : j ≤ n
    · rw [show n+1-j = (n-j)+1 by omega,Lengths.pairs_succ]
    · rw [show n+1-j = 0 by omega,show n-j = 0 by omega,Nat.add_zero]

theorem prior_sum (sub : U ⊆ s) (j : Nat) :
    (∑ y ∈ U, (D.prior U 0 y - j)) = Lengths.pairs (U.card - j) := by
  rw [← sum_sub_range,← D.prior_image sub 0]
  exact (sum_image (s:=U) (g:=D.prior U 0) (f:=fun i : Nat => i-j)
    fun _ hx _ hy => D.prior_inj sub 0 hx hy).symm

theorem prior_bonus (sub : U ⊆ s) (j c : Nat) :
    (∑ y ∈ U, hit (j ≤ D.prior U 0 y ∧ D.prior U 0 y < c)) ≤ c-j := by
  rw [sum_hit,← card_range (c-j)]
  apply card_le_card_of_injOn (fun y => D.prior U 0 y - j)
  · intro x hx
    obtain ⟨_,lo,hi⟩ := mem_filter.mp hx
    exact mem_range.mpr (by change D.prior U 0 x - j < c-j; omega)
  · intro x hx y hy eq
    change D.prior U 0 x - j = D.prior U 0 y - j at eq
    obtain ⟨a,b,_⟩ := mem_filter.mp hx
    obtain ⟨c,d,_⟩ := mem_filter.mp hy
    exact D.prior_inj sub 0 a c (by omega)

end
end H28.Leg
