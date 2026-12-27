module

public import H28.Prefix

@[expose] public section

/-!
One side of the three-gate bound. A pair of labels determines a cell, so
each row contains at most one cell in each column. Reserve every non-hit
in a column with index above S. In any row the hits and reserves together
occupy at most T cells. In a high column the reserves and the opposite-side
excess cover the column excess, up to the specified bonus.
-/

namespace H28.Rows
open Finset
noncomputable section
open scoped Classical

variable {α : Type}

def row (M : Finset (α × α)) (x : α) := (M.filter fun p => p.1 = x).card
def col (M : Finset (α × α)) (y : α) := (M.filter fun p => p.2 = y).card

theorem sum_row {U : Finset α} {M : Finset (α × α)} (h : M ⊆ U ×ˢ U) :
    ∑ x ∈ U, row M x = M.card := by
  unfold row
  rw [sum_card_fiberwise_eq_card_filter M U Prod.fst]
  exact congrArg Finset.card (filter_true_of_mem fun _ m => (mem_product.mp (h m)).1)

theorem sum_col {U : Finset α} {M : Finset (α × α)} (h : M ⊆ U ×ˢ U) :
    ∑ y ∈ U, col M y = M.card := by
  unfold col
  rw [sum_card_fiberwise_eq_card_filter M U Prod.snd]
  exact congrArg Finset.card (filter_true_of_mem fun _ m => (mem_product.mp (h m)).2)

theorem row_eq {U : Finset α} {M : Finset (α × α)} (h : M ⊆ U ×ˢ U) (x : α) :
    row M x = (U.filter fun y => (x,y) ∈ M).card := by
  apply card_nbij' Prod.snd (fun y => (x,y))
  · intro p hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp (h m)).2,e ▸ m⟩
  · exact fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).2,rfl⟩
  · exact fun p m => Prod.ext (mem_filter.mp m).2.symm rfl
  · exact fun _ _ => rfl

theorem col_eq {U : Finset α} {M : Finset (α × α)} (h : M ⊆ U ×ˢ U) (y : α) :
    col M y = (U.filter fun x => (x,y) ∈ M).card := by
  apply card_nbij' Prod.fst (fun x => (x,y))
  · intro p hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp (h m)).1,e ▸ m⟩
  · exact fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).2,rfl⟩
  · exact fun p m => Prod.ext rfl (mem_filter.mp m).2.symm
  · exact fun _ _ => rfl

private theorem split_count {β : Type} [DecidableEq β] {M H : Finset β} (h : H ⊆ M)
    (p : β → Prop) [DecidablePred p] :
    (H.filter p).card + ((M.filter fun z => z ∉ H).filter p).card = (M.filter p).card := by
  have e : M.filter (fun z => z ∈ H) = H :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr h)
  have c := card_filter_add_card_filter_not (s := M.filter p) (fun z => z ∈ H)
  rw [filter_comm p,filter_comm p,e] at c
  exact c

theorem sum_mono {U : Finset α} {f g : α → Nat} (h : ∀ x ∈ U, f x ≤ g x) :
    ∑ x ∈ U, f x ≤ ∑ x ∈ U, g x := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact Nat.add_le_add (h x (mem_insert_self _ _)) (ih fun y m => h y (mem_insert_of_mem m))

/-- The one-side estimate. All subtractions are truncated natural subtraction. -/
theorem bound (U : Finset α) (M H : Finset (α × α)) (N j bonus : α → Nat) (a T S : Nat)
    (hM : M ⊆ U ×ˢ U) (hH : H ⊆ M)
    (hj : ∀ y ∈ U, col M y + N y = j y)
    (ha : ∀ x ∈ U, row H x ≤ a)
    (hS : ∀ y ∈ U, col H y + min S (N y) ≤ S + bonus y)
    (hT : a + (U.filter fun y => S < j y).card ≤ T) :
    H.card + (∑ x ∈ U, (row M x - T)) + (∑ y ∈ U, (j y - S)) ≤
      M.card + (∑ y ∈ U, (N y - S)) + (∑ y ∈ U, bonus y) := by
  let D := M.filter fun p => p ∉ H
  let R := D.filter fun p => S < j p.2
  have hRD : R ⊆ D := filter_subset _ _
  have hR : R ⊆ U ×ˢ U := hRD.trans ((filter_subset _ M).trans hM)
  have rows : ∑ x ∈ U, (row H x + (row M x - T) + row R x) ≤ ∑ x ∈ U, row M x := by
    apply sum_mono
    intro x hx
    have e : row H x + row D x = row M x := split_count hH (fun p => p.1 = x)
    have d : row R x ≤ row D x := card_le_card (filter_subset_filter _ hRD)
    have c : row R x ≤ (U.filter fun y => S < j y).card := by
      rw [row_eq hR]
      apply card_le_card
      intro y hy
      obtain ⟨m,r⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨m,(mem_filter.mp r).2⟩
    have := ha x hx
    omega
  have cols : ∑ y ∈ U, (j y - S) ≤ ∑ y ∈ U, (col R y + (N y - S) + bonus y) := by
    apply sum_mono
    intro y hy
    by_cases high : S < j y
    · have e : col H y + col D y = col M y := split_count hH (fun p => p.2 = y)
      have eq : col R y = col D y := by
        unfold col R
        rw [filter_comm]
        exact congrArg Finset.card (filter_true_of_mem fun p m => by
          rw [(mem_filter.mp m).2]
          exact high)
      have := hj y hy
      have := hS y hy
      omega
    · omega
  rw [sum_add_distrib,sum_add_distrib,sum_row (hH.trans hM),sum_row hR,sum_row hM] at rows
  rw [sum_add_distrib,sum_add_distrib,sum_col hR] at cols
  omega

end
end H28.Rows
