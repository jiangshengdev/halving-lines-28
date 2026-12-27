module

public import H28.GateSplit

@[expose] public section

/-! Mixed exchanges in a leg with one free label. We count predecessors of that
label in the two moving groups. These counts are monotone in opposite directions
even when the free label moves in or out of the first eleven slots. -/

namespace H28.Free
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {z : α} {t u k : Nat}
variable (P : Free A B C z)
include P

theorem prior_right (tu : t ≤ u) (hu : u ≤ A.len) :
    A.prior B.team u z ≤ A.prior B.team t z := by
  apply card_le_card
  intro x hx
  obtain ⟨m,r⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨m,Outward.precedes P.toChain.right m P.nb tu hu r⟩

theorem prior_left (tu : t ≤ u) (hu : u ≤ A.len) :
    A.prior C.team t z ≤ A.prior C.team u z := by
  apply card_le_card
  intro x hx
  obtain ⟨m,r⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨m,(A.total u (C.team_sub m) P.member (A.ne r)).resolve_right ?_⟩
  intro q
  obtain ⟨_,_,_,e⟩ := A.change tu hu r q
  exact P.nc (P.toChain.from_left e m)

theorem prior_balance (ht : t ≤ A.len) (high : 11 ≤ A.rank t z) :
    A.team.card + A.prior B.team t z + A.prior C.team t z = A.rank t z := by
  have bound := A.rank_bound P.member t
  rw [P.size] at bound
  rw [A.prior_eq B.team_sub P.member,A.prior_eq C.team_sub P.member]
  simpa only [hit_no (lt_irrefl _),Nat.add_zero] using P.balance high bound.le ht

/-- The initial shortfall of B-predecessors is covered by C-predecessors at the end. -/
theorem prior_floor :
    11 - A.team.card - A.prior B.team 0 z ≤ min (A.prior C.team A.len z) (14 - A.team.card) := by
  obtain ⟨t,ht,h⟩ := A.outsider P.member P.na
  have := P.prior_balance ht h
  have := P.prior_right (Nat.zero_le _) ht
  have := P.prior_left ht le_rfl
  omega

/-- The indicator that z starts in the first k is a discrete difference of
shortfalls. On summing over consecutive gates the internal terms cancel. -/
theorem exits_diff (lo : 12 ≤ k) (hi : k ≤ 14) :
    A.exits B.team k + (k - A.team.card - A.prior B.team 0 z) =
    k - A.team.card + (k - 1 - A.team.card - A.prior B.team 0 z) := by
  have h := P.exits (k:=k) (by omega) hi
  rw [P.toPacked.right_drop hi] at h ⊢
  rw [A.prior_eq B.team_sub P.member]
  by_cases l : A.rank 0 z < k
  · rw [hit_yes l] at h
    have := A.front_mono B.team 0 l.le
    omega
  · rw [hit_no l] at h
    have := A.front_mono B.team 0 (le_of_not_gt l)
    omega

/-- Each rightward step of z in the three gates raises the C-predecessor
count by at least one, entirely within the interval being charged. -/
theorem push_limit :
    A.push z 12 + A.push z 13 + A.push z 14 + (11 - A.team.card - A.prior B.team 0 z) ≤
      min (A.prior C.team A.len z) (14 - A.team.card) := by
  let v (t : Nat) := min (A.prior C.team t z) (14 - A.team.card) -
    (11 - A.team.card - A.prior B.team 0 z)
  have h : v 0 + A.mass (fun x _ g => x=z ∧ band g) ≤ v A.len := by
    apply span.sandwich (Nat.zero_le _)
    intro t _ ht
    by_cases q : ∃ x y, A.step t x y ∧ x=z ∧ band (A.rank t y)
    · obtain ⟨x,y,e,hx,lo,hi⟩ := q
      subst x
      rw [A.atom_step e,hit_yes ⟨rfl,lo,hi⟩]
      obtain ⟨a,b,_⟩ := A.exchange e
      have := P.prior_right (Nat.zero_le _) ht.le
      have := P.prior_right (u:=t+1) (Nat.le_succ t) ht
      have := P.prior_balance ht.le (by omega)
      have := P.prior_balance (t:=t+1) ht (by omega)
      unfold v
      omega
    · unfold Leg.atom
      rw [hit_no q,Nat.add_zero]
      have := P.prior_left (u:=t+1) (Nat.le_succ t) ht
      unfold v
      omega
  rw [A.push_band] at h
  have := P.prior_floor
  unfold v at h
  omega

theorem mixed :
    A.load ≤ A.tri B.team + A.tri C.team + (2*(13-A.team.card)-1) +
      min (A.prior B.team 0 z) (14-A.team.card) +
      min (A.prior C.team A.len z) (14-A.team.card) := by
  have := P.toPacked.cap
  have := P.exits_diff (k:=12) (by decide) (by decide)
  have := P.exits_diff (k:=13) (by decide) (by decide)
  have := P.exits_diff (k:=14) (by decide) (by decide)
  have := P.push_limit
  unfold Leg.load
  rw [A.tri_eq,A.tri_eq,P.piece (k:=12) (by decide),P.piece (k:=13) (by decide),
    P.piece (k:=14) (by decide)]
  omega

end
end H28.Free
