module

public import H28.Assignment
public import H28.Prior
public import H28.Coarse

@[expose] public section

/-!
No blocked-permutation optimization is needed for the coarse cases. Charge
high-index non-hits to their column and use the small number of such columns
to keep each row within its allowance. The row excesses cancel between sides.
-/
namespace H28
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C D E : Leg s} {U : Finset α}
variable {M N : Finset (α × α)} {x y z : α} {S T b c : Nat}

def SideCost (D : Leg s) (U : Finset α) (M N : Finset (α × α)) (T S b : Nat) :=
  D.tri U + (∑ x ∈ U, (Rows.row M x - T)) + Lengths.pairs (U.card-S) ≤
    M.card + (∑ y ∈ U, (Rows.row N y - S)) + b

namespace Share
variable (h : Share D U M N)
include h

theorem total (sub : U ⊆ s) : M.card + N.card = Lengths.pairs U.card := by
  have eq : (∑ y ∈ U, (Rows.col M y + Rows.row N y)) = ∑ y ∈ U, D.prior U 0 y :=
    sum_congr rfl fun y hy => h.partition y hy
  rw [sum_add_distrib,Rows.sum_col h.sub,Rows.sum_row h.opp] at eq
  rw [eq]
  simpa only [Nat.sub_zero] using D.prior_sum sub 0

theorem count_le (y : α) (hy : y ∈ U) :
    Rows.col (D.swaps U band) y + Rows.row N y ≤ D.prior U 0 y := by
  rw [← h.partition y hy]
  exact Nat.add_le_add_right (card_le_card (filter_subset_filter _ h.covers)) _

theorem charge (sub : U ⊆ s) (o : Outward D U)
    (bonus : α → Nat) (allow : 3 + D.inside U 11 + (U.card-(S+1)) ≤ T)
    (columns : ∀ y ∈ U, Rows.col (D.swaps U band) y + min S (Rows.row N y) ≤ S + bonus y)
    (extra : ∑ y ∈ U, bonus y ≤ b) : SideCost D U M N T S b := by
  have hT : 3 + D.inside U 11 + (U.filter fun y => S < D.prior U 0 y).card ≤ T := by
    rw [D.prior_high sub];exact allow
  have p := Rows.bound U M (D.swaps U band) (Rows.row N) (D.prior U 0) bonus
    (3+D.inside U 11) T S h.sub h.covers h.partition (fun x _ => D.row_cap sub o x) columns hT
  rw [D.prior_sum sub,← D.internal_card] at p
  exact p.trans (Nat.add_le_add_left extra _)

theorem combine (sub : U ⊆ s) (one : SideCost D U M N T S b) (two : SideCost E U N M S T c) :
    D.tri U + E.tri U ≤ Lengths.pairs U.card - Lengths.pairs (U.card-T) -
      Lengths.pairs (U.card-S) + b + c := by
  have p := h.total sub
  unfold SideCost at one two
  omega

end Share

namespace Full
variable (P : Full A B C)
include P

theorem side (h : Share A B.team M N) (lo : 14-A.team.card ≤ S)
    (allow : 3 + A.inside B.team 11 + (B.team.card-(S+1)) ≤ T) :
    SideCost A B.team M N T S 0 := by
  apply h.charge B.team_sub P.toChain.right (fun _ => 0) allow _ (by simp)
  intro y hy
  rcases h.col_witness y with no|⟨t,x,e,⟨l,r⟩,num⟩
  · omega
  have eq := P.balance (show 11 ≤ A.rank t y by omega) (by omega) e.1.le
  rw [A.prior_eq B.team_sub (B.team_sub hy)] at num
  omega

theorem limit : FullLimit A B C := by
  obtain ⟨M,N,h,k⟩ := P.toChain.assign B.team
  let T := max (3+A.inside B.team 11) (14-0-C.team.card)
  let S := max (3+C.inside B.team 11) (14-0-A.team.card)
  have a := P.total
  have b := P.small_total
  have c := P.toPacked.cap
  have d := P.rot.rot.toPacked.cap
  have first : SideCost A B.team M N T S 0 :=
    P.side h (le_max_right _ _) (by unfold S T;omega)
  have second : SideCost C.rev B.team N M S T 0 := by
    apply P.rot.rot.dual.side k
    · unfold T
      exact le_max_right _ _
    · simp only [Leg.rev_team,Leg.inside_rev]
      unfold S T
      omega
  have result := h.combine B.team_sub first second
  simp only [C.tri_rev,Nat.add_zero] at result
  exact result

end Full

namespace Free
variable (P : Free A B C z)
include P

theorem column (h : Share A B.team M N) (l : 13-A.team.card ≤ S)
    (y : α) (hy : y ∈ B.team) :
    Rows.col (A.swaps B.team band) y + min S (Rows.row N y) ≤
      S + hit (14-A.team.card ≤ A.prior B.team 0 y ∧ A.prior B.team 0 y < A.prior B.team 0 z) := by
  rcases h.col_witness y with none|⟨t,x,e,⟨lo,hi⟩,num⟩
  · omega
  have all := h.count_le y hy
  have bal := P.balance (show 11 ≤ A.rank t y by omega) (by omega) e.1.le
  rw [← A.prior_eq B.team_sub (B.team_sub hy)] at bal
  by_cases hh : Rows.col (A.swaps B.team band) y + min S (Rows.row N y) ≤ S
  · omega
  have same : 14-A.team.card ≤ A.prior B.team 0 y := by omega
  have ahead : A.rank t y < A.rank t z := by
    have diff : A.rank t y ≠ A.rank t z :=
      fun eq => P.nb ((A.rank_inj t (B.team_sub hy) P.member eq) ▸ hy)
    by_contra! r
    rw [hit_yes (show A.rank t z < A.rank t y by omega)] at bal
    omega
  have start := P.toPacked.right_start hy P.nb e.1.le ((A.rank_cmp (B.team_sub hy) P.member).mp ahead)
  have rank := A.prior_lt hy start
  rw [hit_yes ⟨same,rank⟩]
  omega

theorem side (h : Share A B.team M N) (lo : 13-A.team.card ≤ S)
    (allow : 3 + (B.team.card-(S+1)) ≤ T) :
    SideCost A B.team M N T S (A.prior B.team 0 z - (14-A.team.card)) := by
  exact h.charge B.team_sub P.toChain.right _ (by rw [P.none_small.1,Nat.add_zero];exact allow)
    (P.column h lo) (A.prior_bonus B.team_sub _ _)

theorem complementary : A.prior B.team 0 z + C.prior B.team C.len z = B.team.card := by
  have eq : B.team.filter (fun u => ¬A.R 0 u z) = B.team.filter (fun u => C.R C.len u z) := by
    apply filter_congr
    intro u hu
    have ne : u ≠ z := fun e => P.nb (e ▸ hu)
    exact (A.w.flip (t:=A.stamp 0) (B.team_sub hu) P.member ne).trans (P.ca u z).symm
  have total := card_filter_add_card_filter_not (s:=B.team) (fun u => A.R 0 u z)
  rw [eq] at total
  exact total

theorem limit : FreeLimit A B C z := by
  obtain ⟨M,N,h,k⟩ := P.toChain.assign B.team
  let T := max (3+0) (14-1-C.team.card)
  let S := max (3+0) (14-1-A.team.card)
  have a := P.total
  have c := P.toPacked.cap
  have d := P.rot.rot.toPacked.cap
  have first : SideCost A B.team M N T S (A.prior B.team 0 z - (14-A.team.card)) :=
    P.side h (le_max_right _ _) (by unfold S T;omega)
  have second : SideCost C.rev B.team N M S T (C.rev.prior B.team 0 z - (14-C.team.card)) := by
    apply P.rot.rot.dual.side k
    · unfold T
      exact le_max_right _ _
    · simp only [Leg.rev_team]
      unfold S T
      omega
  have eq : C.rev.prior B.team 0 z = C.prior B.team C.len z :=
    congrArg Finset.card (filter_congr fun _ _ => C.rev_start)
  have result := h.combine B.team_sub first second
  rw [C.tri_rev,eq] at result
  have := P.complementary
  unfold FreeLimit Lengths.cap
  unfold S T at result
  omega

end Free

theorem final_lengths (P : Packed A B C) :
    ∃ X Y Z : Leg s, Full X Y Z ∧
      ((X.team.card=7 ∧ Y.team.card=9 ∧ Z.team.card=9) ∨
       (X.team.card=8 ∧ Y.team.card=8 ∧ Z.team.card=9)) :=
  coarse P (fun p => p.limit) (fun p => p.limit)

end
end H28
