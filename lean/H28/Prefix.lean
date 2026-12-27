module

public import H28.Chain
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Prefix counters on a directed leg. In an outward moving group each mixed
departure consumes exactly one unit of the corresponding prefix counter. -/
namespace H28
open Finset
noncomputable section
open scoped Classical
variable {α : Type}

theorem sum_hit (U : Finset α) (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ U, hit (P x) = (U.filter P).card := by
  rw [card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro x _
  unfold hit
  by_cases p : P x <;> simp [p]

theorem sum_point (U : Finset α) (x : α) (P : Prop) :
    ∑ z ∈ U, hit (z=x ∧ P) = hit (x ∈ U ∧ P) := by
  rw [sum_hit]
  by_cases h : x ∈ U ∧ P
  · have eq : U.filter (fun z => z=x ∧ P) = {x} := by
      ext z
      rw [mem_filter,mem_singleton]
      exact ⟨fun k => k.2.1,fun e => ⟨e.symm ▸ h.1,e,h.2⟩⟩
    rw [eq,card_singleton,hit_yes h]
  · rw [hit_no h]
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr (fun z hz a => h ⟨a.1 ▸ hz,a.2⟩)

namespace Leg
variable {s : Finset α} (D : Leg s) {x y z : α} {t j i k : Nat} {U V : Finset α}

def front (U : Finset α) (k t : Nat) :=
  (U.filter (fun x => D.rank t x < k)).card

def prior (U : Finset α) (t : Nat) (y : α) := (U.filter fun x => D.R t x y).card

def depart (U : Finset α) (k : Nat) :=
  D.atom (fun x y g => x ∈ U ∧ y ∉ U ∧ g=k)

def exits (U : Finset α) (k : Nat) := span 0 D.len (D.depart U k)

theorem front_sum (U : Finset α) (k t : Nat) :
    D.front U k t = ∑ z ∈ U, hit (D.rank t z < k) := (sum_hit _ _).symm

theorem front_union (d : Disjoint U V) (k t : Nat) :
    D.front (U ∪ V) k t = D.front U k t + D.front V k t := by
  rw [D.front_sum,D.front_sum,D.front_sum,sum_union d]

theorem front_single (x : α) (k t : Nat) : D.front {x} k t = hit (D.rank t x < k) := by
  rw [D.front_sum,sum_singleton]

theorem full (t : Nat) (hk : k ≤ s.card) : D.front s k t = k := D.w.prefix_card _ _ hk

theorem all_low (h : ∀ z ∈ U, D.rank t z < k) : D.front U k t = U.card :=
  congrArg Finset.card (filter_true_of_mem h)

theorem all_high (h : ∀ z ∈ U, k ≤ D.rank t z) : D.front U k t = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun z hz => Nat.not_lt.mpr (h z hz))

theorem own_low (ht : t ≤ D.len) (hk : 11 ≤ k) : D.front D.team k t = D.team.card :=
  D.all_low fun _ hx => lt_of_lt_of_le (D.low hx ht) hk

theorem front_mono (U : Finset α) (t : Nat) (ik : i ≤ k) :
    D.front U i t ≤ D.front U k t :=
  card_le_card (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,lt_of_lt_of_le (mem_filter.mp h).2 ik⟩)

theorem prior_eq (sub : U ⊆ s) (hy : y ∈ s) (t : Nat) :
    D.prior U t y = D.front U (D.rank t y) t :=
  congrArg Finset.card (filter_congr fun _ h => (D.rank_cmp (sub h) hy).symm)

theorem rev_front (ht : t ≤ D.len) (U : Finset α) (k : Nat) :
    D.rev.front U k t = D.front U k (D.len-t) := by
  simp only [front,D.rev_rank ht]

@[simp] theorem rev_front_start (U : Finset α) (k : Nat) :
    D.rev.front U k 0 = D.front U k D.len := D.rev_front (Nat.zero_le _) _ _

@[simp] theorem rev_front_end (U : Finset α) (k : Nat) :
    D.rev.front U k D.rev.len = D.front U k 0 := by
  rw [rev_len,D.rev_front le_rfl,Nat.sub_self]

theorem idle_order (ht : t < D.len) (h : ¬∃ x y, D.step t x y) :
    D.R (t+1) x y ↔ D.R t x y := by
  constructor
  · intro r
    refine (D.total t (D.domain r).1 (D.domain r).2 (D.ne r)).resolve_right ?_
    exact fun q => h ⟨y,x,ht,q,r⟩
  · intro r
    refine (D.total (t+1) (D.domain r).1 (D.domain r).2 (D.ne r)).resolve_right ?_
    exact fun q => h ⟨x,y,ht,r,q⟩

theorem idle_rank (ht : t < D.len) (h : ¬∃ x y, D.step t x y) (x : α) :
    D.rank (t+1) x = D.rank t x :=
  congrArg Finset.card (filter_congr fun _ _ => D.idle_order ht h)

theorem idle_front (ht : t < D.len) (h : ¬∃ x y, D.step t x y) (U : Finset α) (k : Nat) :
    D.front U k (t+1) = D.front U k t := by simp only [front,D.idle_rank ht h]

theorem front_step (e : D.step t x y) (U : Finset α) (k : Nat) :
    D.front U k t + hit (y ∈ U ∧ D.rank t y = k) =
    D.front U k (t+1) + hit (x ∈ U ∧ D.rank t y = k) := by
  rw [D.front_sum,D.front_sum,← sum_point,← sum_point,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have ne := D.ne e.2.1
  obtain ⟨a,b,c⟩ := D.exchange e
  by_cases zx : z=x
  · subst z
    simp only [ne,false_and,true_and,hit_no (not_false),Nat.add_zero]
    unfold hit
    split <;> split <;> split <;> omega
  by_cases zy : z=y
  · subst z
    simp only [zx,false_and,true_and,hit_no (not_false),Nat.add_zero]
    unfold hit
    split <;> split <;> split <;> omega
  · simp only [zx,zy,false_and,D.unchanged e zx zy]

theorem inc_front (sub : U ⊆ s) (hx : x ∈ U) (k : Nat) (eq : D.rank t x = k) :
    D.front U (k+1) t = D.front U k t + 1 := by
  have id : U.filter (fun z => D.rank t z < k+1) =
      insert x (U.filter fun z => D.rank t z < k) := by
    ext z
    rw [mem_filter,mem_insert,mem_filter]
    constructor
    · rintro ⟨m,h⟩
      by_cases l : D.rank t z < k
      · exact .inr ⟨m,l⟩
      exact .inl (D.rank_inj t (sub m) (sub hx) (by omega))
    · rintro (rfl|⟨m,h⟩)
      · exact ⟨hx,by omega⟩
      · exact ⟨m,by omega⟩
  unfold front
  rw [id,card_insert_of_notMem]
  exact fun h => (Nat.ne_of_lt (mem_filter.mp h).2) eq

theorem same_front (sub : U ⊆ s) (hx : x ∈ s) (nx : x ∉ U) (k : Nat) (eq : D.rank t x = k) :
    D.front U (k+1) t = D.front U k t := by
  unfold front
  apply congrArg Finset.card
  refine filter_congr ?_
  intro z m
  have ne : D.rank t z ≠ D.rank t x :=
    fun h => nx ((D.rank_inj t (sub m) hx h) ▸ m)
  omega

theorem team_away (e : D.step t x y) (hi : 11 ≤ D.rank t y) : x ∉ D.team ∧ y ∉ D.team := by
  have h := D.exchange e
  exact ⟨fun m => by have := D.low (t:=t+1) m e.1;omega,fun m => by have := D.low m e.1.le;omega⟩

end Leg

namespace Outward
variable {s : Finset α} {D : Leg s} {U : Finset α} (o : Outward D U)
variable {t j : Nat}
include o

theorem flow (k : Nat) (ht : t < D.len) :
    D.front U k t = D.front U k (t+1) + D.depart U k t := by
  by_cases h : ∃ x y, D.step t x y
  · obtain ⟨x,y,e⟩ := h
    have eq := D.front_step e U k
    unfold Leg.depart
    rw [D.atom_step e]
    by_cases a : y ∈ U
    · have b := o e a
      simp only [a,b,not_true_eq_false,true_and,false_and,hit_no not_false,Nat.add_zero] at eq ⊢
      omega
    · simp only [a,not_false_eq_true,true_and,false_and,hit_no not_false,Nat.add_zero] at eq ⊢
      exact eq
  · unfold Leg.depart
    rw [D.atom_idle h,D.idle_front ht h,Nat.add_zero]

theorem drop (k : Nat) : D.front U k 0 = D.front U k D.len + D.exits U k :=
  span.transfer (Nat.zero_le _) (fun _ _ h => o.flow k h)

theorem monotone (k : Nat) (le : t ≤ j) (hi : j ≤ D.len) : D.front U k j ≤ D.front U k t := by
  have h := span.transfer (h:=D.front U k) (f:=D.depart U k) le
    (fun _ _ l => o.flow k (lt_of_lt_of_le l hi))
  exact h.symm ▸ Nat.le_add_right _ _

theorem precedes {x y : α} (hx : x ∈ U) (hy : y ∉ U)
    (le : t ≤ j) (hi : j ≤ D.len) (r : D.R j x y) : D.R t x y := by
  refine (D.total t (D.domain r).1 (D.domain r).2 (D.ne r)).resolve_right ?_
  intro h
  obtain ⟨_,_,_,e⟩ := D.change le hi h r
  exact hy (o e hx)

end Outward
end
end H28
