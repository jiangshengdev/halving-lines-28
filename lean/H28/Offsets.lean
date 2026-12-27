module

public import H28.GateSplit

@[expose] public section

/-! Offsets count the outsiders before a local gate. On an outward leg,
an inversion of offsets can only occur at disjoint local gates. -/
namespace H28
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s U : Finset α} {x y v z : α} {t u : Nat}

namespace Leg
variable (D : Leg s)

def offset (U : Finset α) (t : Nat) (y : α) := D.rank t y - D.prior U t y

private theorem prior_bound (sub : U ⊆ s) (hy : y ∈ s) :
    D.prior U t y ≤ D.rank t y := by
  rw [D.prior_eq sub hy]
  exact (card_le_card (filter_subset_filter _ sub)).trans
    (D.full t (D.rank_bound hy t).le).le

/-- Counts just outside the adjacent pair of slots. -/
private theorem pair_front (sub : U ⊆ s) (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    D.front U (D.rank t x) t + 1 = D.prior U t y ∧
    D.front U (D.rank t y + 1) t = D.prior U t y + 1 := by
  rw [D.prior_eq sub (sub hy)]
  constructor
  · rw [(D.exchange e).1, D.inc_front sub hx _ rfl]
  · exact D.inc_front sub hy _ rfl

theorem offset_separated (o : Outward D U) (sub : U ⊆ s)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v z) (hv : v ∈ U) (hz : z ∈ U)
    (tu : t < u) (inv : D.offset U u z < D.offset U t y) :
    D.prior U t y + 1 < D.prior U u z ∨ D.prior U u z + 1 < D.prior U t y := by
  have cmp {i j : Nat} (le : i ≤ j) : D.front U i u ≤ D.front U j t :=
    (o.monotone i tu.le f.1.le).trans (D.front_mono U t le)
  have left := (D.pair_front sub e hx hy).1
  have right := (D.pair_front sub f hv hz).2
  have adj := (D.exchange e).1
  have same : D.rank u z ≤ D.rank t y → D.prior U u z ≤ D.prior U t y := by
    rw [D.prior_eq sub (sub hz), D.prior_eq sub (sub hy)]
    exact fun le => cmp le
  have one : D.rank u z < D.rank t y → D.prior U u z + 1 ≤ D.prior U t y := by
    rw [← right, D.prior_eq sub (sub hy)]
    exact fun lt => cmp lt
  have two : D.rank u z + 1 < D.rank t y → D.prior U u z + 1 < D.prior U t y := by
    intro lt
    have le := cmp (i := D.rank u z + 1) (j := D.rank t x) (by omega)
    omega
  unfold offset at inv
  omega

private theorem prior_inter (hy : y ∈ s) :
    D.prior U t y = D.front (U ∩ s) (D.rank t y) t := by
  rw [← D.prior_eq inter_subset_right hy]
  apply congrArg Finset.card
  ext z
  rw [mem_filter, mem_filter, mem_inter]
  exact ⟨fun h => ⟨⟨h.1,(D.domain h.2).1⟩, h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩

/-- Reflecting the exchange preserves both its outsider count and its local gate. -/
theorem rev_offset (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) :
    D.rev.offset U (D.len-1-t) x = D.offset U t y ∧
    D.rev.prior U (D.len-1-t) x = D.prior U t y := by
  obtain ⟨xs,ys⟩ := D.domain e.2.1
  have len := e.1
  have ht : D.len-1-t ≤ D.len := by omega
  have time_eq : D.len-(D.len-1-t) = t+1 := by omega
  have r : D.rev.rank (D.len-1-t) x = D.rank t y := by
    rw [D.rev_rank ht, time_eq, (D.exchange e).2.1, (D.exchange e).1]
  have p : D.rev.prior U (D.len-1-t) x = D.prior U t y := by
    rw [D.rev.prior_inter xs, D.prior_inter ys, r, D.rev_front ht, time_eq]
    have h := D.front_step e (U ∩ s) (D.rank t y)
    rw [hit_yes ⟨mem_inter.mpr ⟨hy,ys⟩,rfl⟩, hit_yes ⟨mem_inter.mpr ⟨hx,xs⟩,rfl⟩] at h
    exact (Nat.add_right_cancel h).symm
  exact ⟨congrArg₂ Nat.sub r p, p⟩

end Leg

namespace Packed
variable {A B C : Leg s} (P : Packed A B C)
include P

/-- Clamping the outsider count to the column range retains all three gate
counts. A small gate can move to at most 11, a large offset stays above 14. -/
theorem offset_range (e : A.step t x y) (hx : x ∈ B.team) (hy : y ∈ B.team) :
    ∀ g, 12 ≤ g → g ≤ 14 →
      (A.rank t y = g ↔
        max A.team.card (min 14 (A.offset B.team t y)) + A.prior B.team t y = g) := by
  have ys := B.team_sub hy
  have bound := A.prior_bound (t := t) B.team_sub ys
  have pos : 0 < A.prior B.team t y :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e.2.1⟩⟩
  have size := P.size
  have rank := A.rank_bound ys t
  let k := max 11 (A.rank t y)
  have lo : 11 ≤ k := le_max_left _ _
  have hi : A.rank t y ≤ k := le_max_right _ _
  have full : A.front (A.team ∪ B.team) k t ≤ k := by
    exact (card_le_card (filter_subset_filter _ (union_subset A.team_sub B.team_sub))).trans
      (A.full t (show k ≤ s.card by unfold k; omega)).le
  rw [A.front_union P.disjoint, A.own_low e.1.le lo] at full
  have cmp := A.front_mono B.team t hi
  rw [← A.prior_eq B.team_sub ys] at cmp
  unfold k at full cmp
  unfold Leg.offset
  intro g low high
  omega

end Packed
end
end H28
