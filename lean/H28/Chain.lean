module

public import H28.LegCount

@[expose] public section

/-!
Three legs with reversed seams. Outsider monotonicity follows before any
prefix rearrangement, by using the nonresident's excursion in the next leg.
-/
namespace H28
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {x y : α} {t : Nat}

def Seam (A B : Leg s) := ∀ x y, A.finish x y ↔ B.start y x

theorem Seam.dual (h : Seam A B) : Seam B.rev A.rev := by
  intro x y
  rw [B.rev_finish,A.rev_start,h y x]

theorem Seam.ranks (h : Seam A B) (hx : x ∈ s) :
    A.rank A.len x + B.rank 0 x + 1 = s.card := by
  have hr : A.w.below (A.stamp A.len + A.w.L) x = B.w.below (B.stamp 0) x := by
    ext z
    rw [A.w.mem_below,B.w.mem_below,A.w.antipode]
    exact h _ _
  have r := A.w.rank_mirror hx (A.stamp A.len)
  unfold Word.rank at r
  rw [hr] at r
  exact r

theorem Seam.last (h : Seam A B) (n : s.card = 25) (hx : x ∈ B.team) :
    14 ≤ A.rank A.len x := by
  have := h.ranks (B.team_sub hx)
  have := B.low hx (Nat.zero_le _)
  omega

theorem Seam.first (h : Seam A B) (n : s.card = 25) (hx : x ∈ A.team) :
    14 ≤ B.rank 0 x := by
  have := h.ranks (A.team_sub hx)
  have := A.low hx le_rfl
  omega

theorem Seam.disjoint (h : Seam A B) (n : s.card = 25) : Disjoint A.team B.team := by
  apply disjoint_left.mpr
  intro x hx hy
  have := h.last n hy
  have := A.low hx le_rfl
  omega

structure Chain (A B C : Leg s) : Prop where
  ab : Seam A B
  bc : Seam B C
  ca : Seam C A
  once : ∀ x y, hit (A.meets x y) + hit (B.meets x y) + hit (C.meets x y) ≤ 1

/-- Membership in `U` never moves to the left across a nonmember. -/
def Outward (A : Leg s) (U : Finset α) :=
  ∀ {t x y}, A.step t x y → y ∈ U → x ∈ U

namespace Chain
variable (K : Chain A B C)
include K

theorem rot : Chain B C A := by
  refine ⟨K.bc,K.ca,K.ab,fun x y => ?_⟩
  have := K.once x y
  omega

theorem dual : Chain A.rev C.rev B.rev := by
  refine ⟨K.ca.dual,K.bc.dual,K.ab.dual,fun x y => ?_⟩
  rw [A.rev_meets,C.rev_meets,B.rev_meets]
  have := K.once x y
  omega

theorem one (m : A.meets x y) : ¬B.meets x y ∧ ¬C.meets x y := by
  have h := K.once x y
  rw [hit_yes m] at h
  exact ⟨fun p => by rw [hit_yes p] at h;omega, fun p => by rw [hit_yes p] at h;omega⟩

theorem right : Outward A B.team := by
  intro t x y e hy
  by_contra xout
  obtain ⟨u,l,high⟩ := B.outsider (A.domain e.2.1).1 xout
  have n := (K.one (x:=x) (y:=y) ⟨t,.inl e⟩).1
  have pre := (K.ab y x).mp (A.after e e.1 le_rfl)
  have cmp := B.rank_lt ((B.no_meet n l).mpr pre)
  have := B.low hy l
  omega

theorem left : Outward A.rev C.team := K.dual.right

theorem from_left (e : A.step t x y) (hx : x ∈ C.team) : y ∈ C.team :=
  K.left (A.back_step e) hx

end Chain

structure Packed (A B C : Leg s) : Prop extends Chain A B C where
  size : s.card = 25
  low : A.gate 11 + B.gate 11 + C.gate 11 ≤ 9
  middle : A.gate 13 + B.gate 13 + C.gate 13 = 61
  many : 119 ≤ (A.gate 12 + B.gate 12 + C.gate 12) +
    (A.gate 13 + B.gate 13 + C.gate 13) + (A.gate 14 + B.gate 14 + C.gate 14)
  population : (A.team.card+B.team.card+C.team.card=24 ∧
    A.gate 11+B.gate 11+C.gate 11=9) ∨ A.team.card+B.team.card+C.team.card=25

namespace Packed
variable (P : Packed A B C)
include P

theorem rot : Packed B C A := by
  obtain ⟨K,n,l,m,h,d⟩ := P
  exact ⟨K.rot,n,by omega,by omega,by omega,by omega⟩

theorem dual : Packed A.rev C.rev B.rev := by
  obtain ⟨K,n,l,m,h,d⟩ := P
  refine ⟨K.dual,n,?_,?_,?_,?_⟩ <;> simp only [Leg.gate_rev,Leg.rev_team] <;> omega

theorem disjoint : Disjoint A.team B.team := P.ab.disjoint P.size

theorem cap : A.team.card ≤ 11 := by
  have n := P.size
  have eq := A.w.prefix_card (A.stamp 0) 11 (by omega)
  have sub : A.team ⊆ s.filter (fun x => A.w.rank (A.stamp 0) x < 11) :=
    fun _ hx => mem_filter.mpr ⟨A.team_sub hx,A.low hx (Nat.zero_le _)⟩
  exact (card_le_card sub).trans eq.le

end Packed

namespace Word
variable (w : Sweep s) (W : Window w.L)

def leg₀ : Leg s := ⟨w,W.a,W.b,W.ab,W.short.1,false⟩
def leg₁ : Leg s :=
  ⟨w,W.b+w.L,W.c+w.L,Nat.add_le_add_right W.bc _,W.short.2.1,false⟩
def leg₂ : Leg s := ⟨w,W.c,W.a+w.L,W.ca,W.short.2.2,false⟩

theorem forward_start {a b : Nat} (ab : a ≤ b) (short : b ≤ a+w.L) :
    (Leg.mk w a b ab short false).start x y ↔ w.R a x y := Iff.rfl

theorem forward_finish {a b : Nat} (ab : a ≤ b) (short : b ≤ a+w.L) :
    (Leg.mk w a b ab short false).finish x y ↔ w.R b x y := by
  simp only [Leg.finish,Leg.R,Leg.stamp,Leg.len,Bool.false_eq_true,if_false,
    Nat.add_sub_of_le ab]

theorem collected (F : α → α → Nat → Prop) :
    (w.leg₀ W).mass F + (w.leg₁ W).mass F + (w.leg₂ W).mass F = W.sum (w.score F) := by
  rw [(w.leg₀ W).mass_forward rfl,(w.leg₁ W).mass_forward rfl,(w.leg₂ W).mass_forward rfl]
  rfl

theorem all_gates (i : Nat) :
    (w.leg₀ W).gate i + (w.leg₁ W).gate i + (w.leg₂ W).gate i = w.gates W i :=
  w.collected W _

theorem chain : Chain (w.leg₀ W) (w.leg₁ W) (w.leg₂ W) := by
  constructor
  · intro x y
    unfold leg₀ leg₁
    rw [w.forward_finish,w.forward_start,w.antipode]
  · intro x y
    unfold leg₁ leg₂
    rw [w.forward_finish,w.forward_start,w.antipode]
  · intro x y
    unfold leg₂ leg₀
    rw [w.forward_finish,w.forward_start,w.antipode]
  · intro x y
    have h := Nat.add_le_add (Nat.add_le_add ((w.leg₀ W).meets_charge x y)
      ((w.leg₁ W).meets_charge x y)) ((w.leg₂ W).meets_charge x y)
    rw [w.collected] at h
    exact h.trans (w.sum_pair W x y)

theorem pack (p : Critical w W) : Packed (w.leg₀ W) (w.leg₁ W) (w.leg₂ W) := by
  refine ⟨w.chain W,p.size,?_,?_,?_,?_⟩
  · rw [w.all_gates];exact p.low
  · rw [w.all_gates];exact p.middle
  · rw [w.all_gates,w.all_gates,w.all_gates];exact p.many
  · rw [w.all_gates]
    exact p.population.imp_right And.left

end Word
end
end H28
