module

public import H28.GateSplit

@[expose] public section

/-! At a same-group exchange, record the number of group members strictly
before the higher slot. This index is unchanged under time reversal. At two
complementary indices the shorter and longer prefix counts would require
opposite time orders, ruling out simultaneous occupation of the same cell. -/

namespace H28
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α}

namespace Leg
variable (D : Leg s) {U : Finset α} {g i : Nat}

def cell (U : Finset α) (g i : Nat) :=
  ∃ t x y, D.step t x y ∧ x ∈ U ∧ y ∈ U ∧ D.rank t y = g ∧ D.prior U t y = i

private theorem reverse_occupied (sub : U ⊆ s) (c : D.cell U g i) : D.rev.cell U g i := by
  obtain ⟨t,x,y,e,hx,hy,rfl,rfl⟩ := c
  refine ⟨_,y,x,D.back_step e,hy,hx,D.same_gate e,?_⟩
  have ht := e.1
  rw [D.rev.prior_eq sub (sub hx),D.same_gate e,D.rev_front (by omega),
    show D.len-(D.len-1-t)=t+1 by omega,D.prior_eq sub (sub hy)]
  have eq := D.front_step e U (D.rank t y)
  rw [hit_yes ⟨hy,rfl⟩,hit_yes ⟨hx,rfl⟩] at eq
  omega

theorem rev_cell (sub : U ⊆ s) (g i : Nat) : D.rev.cell U g i ↔ D.cell U g i := by
  refine ⟨fun c => ?_,D.reverse_occupied sub⟩
  simpa only [D.rev_rev] using D.rev.reverse_occupied sub c

theorem cell_front (sub : U ⊆ s) (c : D.cell U g i) :
    ∃ t, t ≤ D.len ∧ D.front U g t = i ∧ D.front U (g-1) t + 1 = i ∧
      D.front U (g+1) t = i+1 := by
  obtain ⟨t,x,y,e,hx,hy,hg,h⟩ := c
  have pair := (D.exchange e).1
  rw [D.prior_eq sub (sub hy),hg] at h
  refine ⟨t,e.1.le,h,?_,?_⟩
  · have q := D.inc_front sub hx (g-1) (t:=t) (by omega)
    rw [show g-1+1=g by omega] at q
    exact q.symm.trans h
  · rw [D.inc_front sub hy _ hg,h]

end Leg

namespace Full
variable {A B C : Leg s} (P : Full A B C) {g i j : Nat}
include P

theorem range_cell (lo : 12 ≤ g) (hi : g ≤ 14) (u : A.cell B.team g i) :
    1 ≤ i ∧ i ≤ g-A.team.card := by
  obtain ⟨t,ht,h,down,_⟩ := A.cell_front B.team_sub u
  have := P.balance (k:=g) (by omega) (by omega) ht
  omega

theorem conflict (lo : 12 ≤ g) (hi : g ≤ 14)
    (u : A.cell B.team g i) (v : A.cell C.team g j) : i+j ≠ g-A.team.card := by
  obtain ⟨t,ht,_,ut,ut'⟩ := A.cell_front B.team_sub u
  obtain ⟨r,hr,_,vr,vr'⟩ := A.cell_front C.team_sub v
  rcases le_total t r with le|le
  · have := Outward.monotone P.toChain.right (g-1) le hr
    have := P.balance (k:=g-1) (by omega) (by omega) hr
    omega
  · have := Outward.monotone P.toChain.right (g+1) le ht
    have := P.balance (k:=g+1) (by omega) (by omega) hr
    omega

end Full
end
end H28
