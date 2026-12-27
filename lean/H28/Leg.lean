module

public import H28.Deep
public import H28.Intervals

@[expose] public section

/-!
A finite directed part of a half-period. `rev` reverses time and keeps the physical
slots. End states belong to the interval but do not themselves label a transition.
-/

namespace H28
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α}

structure Leg (s : Finset α) where
  w : Sweep s
  a : Nat
  b : Nat
  ab : a ≤ b
  short : b ≤ a+w.L
  back : Bool

namespace Leg
variable (D : Leg s) {x y z u v : α} {t j k : Nat}

def len := D.b-D.a
def rev : Leg s := {D with back := !D.back}
def stamp (t : Nat) := if D.back then D.b-t else D.a+t

abbrev R (t : Nat) := D.w.R (D.stamp t)
abbrev rank (t : Nat) := D.w.rank (D.stamp t)
abbrev start := D.R 0
abbrev finish := D.R D.len
def step (t : Nat) (x y : α) := t < D.len ∧ D.R t x y ∧ D.R (t+1) y x
def meets (x y : α) := ∃ t, D.step t x y ∨ D.step t y x
def team := D.w.stay 11 D.a D.b

@[simp] theorem rev_rev : D.rev.rev = D := by simp [rev]
@[simp] theorem rev_len : D.rev.len = D.len := rfl
@[simp] theorem rev_team : D.rev.team = D.team := rfl

theorem bounds (ht : t ≤ D.len) : D.a ≤ D.stamp t ∧ D.stamp t ≤ D.b := by
  have := D.ab
  unfold len at ht
  unfold stamp
  split <;> omega

theorem stamp_surj (l : D.a ≤ j) (r : j ≤ D.b) :
    ∃ t, t ≤ D.len ∧ D.stamp t = j := by
  unfold stamp len
  cases D.back
  · exact ⟨j-D.a,by omega,by simp;omega⟩
  · exact ⟨D.b-j,by omega,by simp;omega⟩

theorem rev_stamp (ht : t ≤ D.len) : D.rev.stamp t = D.stamp (D.len-t) := by
  have := D.ab
  unfold len at *
  simp only [rev,stamp]
  rcases Bool.eq_false_or_eq_true D.back with e|e <;> simp [e] <;> omega

theorem rev_R (ht : t ≤ D.len) : D.rev.R t x y ↔ D.R (D.len-t) x y := by
  unfold R
  rw [D.rev_stamp ht]
  rfl

theorem rev_rank (ht : t ≤ D.len) : D.rev.rank t x = D.rank (D.len-t) x := by
  unfold rank
  rw [D.rev_stamp ht]
  rfl

@[simp] theorem rev_start : D.rev.start x y ↔ D.finish x y := D.rev_R (Nat.zero_le _)

@[simp] theorem rev_finish : D.rev.finish x y ↔ D.start x y := by
  exact (D.rev_R (Nat.le_refl D.len)).trans (by rw [Nat.sub_self])

theorem rev_step (ht : t < D.len) : D.rev.step t x y ↔ D.step (D.len-1-t) y x := by
  unfold step
  rw [rev_len,D.rev_R ht.le,D.rev_R ht,show D.len-(t+1) = D.len-1-t by omega,
    show D.len-1-t+1 = D.len-t by omega]
  exact ⟨fun h => ⟨by omega,h.2.2,h.2.1⟩,fun h => ⟨ht,h.2.2,h.2.1⟩⟩

theorem back_step (e : D.step t x y) : D.rev.step (D.len-1-t) y x := by
  have l := e.1
  rw [D.rev_step (by omega),show D.len-1-(D.len-1-t) = t by omega]
  exact e

@[simp] theorem rev_meets : D.rev.meets x y ↔ D.meets x y := by
  constructor
  · rintro ⟨t,h|h⟩
    · exact ⟨_,.inr ((D.rev_step h.1).mp h)⟩
    · exact ⟨_,.inl ((D.rev_step h.1).mp h)⟩
  · rintro ⟨t,h|h⟩
    · exact ⟨_,.inr (D.back_step h)⟩
    · exact ⟨_,.inl (D.back_step h)⟩

theorem domain (r : D.R t x y) : x ∈ s ∧ y ∈ s := D.w.domain r
theorem ne (r : D.R t x y) : x ≠ y := D.w.ne r
theorem asymm (r : D.R t x y) : ¬ D.R t y x := D.w.asymm r
theorem trans (r : D.R t x y) (q : D.R t y z) : D.R t x z := D.w.trans r q
theorem total (t : Nat) (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
    D.R t x y ∨ D.R t y x := D.w.total _ hx hy ne
theorem rank_lt (h : D.R t x y) : D.rank t x < D.rank t y := D.w.rank_lt h
theorem rank_cmp (hx : x ∈ s) (hy : y ∈ s) :
    D.rank t x < D.rank t y ↔ D.R t x y := D.w.rank_compare hx hy
theorem rank_inj (t : Nat) : Set.InjOn (D.rank t) ↑s := D.w.rank_inj _
theorem rank_bound (hx : x ∈ s) (t : Nat) : D.rank t x < s.card := D.w.rank_lt_card _ hx

theorem forward_stamp (h : D.back = false) (t : Nat) : D.stamp t = D.a+t := by
  simp [stamp,h]

theorem back_stamp (h : D.back = true) (t : Nat) : D.stamp t = D.b-t := by
  simp [stamp,h]

theorem forward_step (h : D.back = false) (ht : t < D.len) :
    D.step t x y ↔ D.w.step (D.a+t) x y := by
  unfold step R
  rw [D.forward_stamp h,D.forward_stamp h,and_iff_right ht]
  rfl

theorem backward_step (h : D.back = true) (ht : t < D.len) :
    D.step t x y ↔ D.w.step (D.b-(t+1)) y x := by
  have := ht
  unfold len at this
  unfold step R Word.step Switch
  rw [D.back_stamp h,D.back_stamp h,and_iff_right ht,show D.b-(t+1)+1=D.b-t by omega,and_comm]

theorem single (e : D.step t x y) (d : D.step t u v) : x=u ∧ y=v := by
  cases h : D.back
  · exact D.w.single ((D.forward_step h e.1).mp e) ((D.forward_step h d.1).mp d)
  · exact (D.w.single ((D.backward_step h e.1).mp e) ((D.backward_step h d.1).mp d)).symm

theorem exchange (e : D.step t x y) :
    D.rank t y = D.rank t x + 1 ∧ D.rank (t+1) x = D.rank t x+1 ∧
    D.rank (t+1) y = D.rank t x := by
  cases h : D.back
  · unfold rank
    rw [D.forward_stamp h,D.forward_stamp h]
    exact D.w.exchange ((D.forward_step h e.1).mp e)
  · have ht := e.1
    obtain ⟨l,r,z⟩ := D.w.exchange ((D.backward_step h ht).mp e)
    unfold len at ht
    rw [show D.b-(t+1)+1 = D.b-t by omega] at r z
    unfold rank
    rw [D.back_stamp h,D.back_stamp h]
    omega

theorem unchanged (e : D.step t x y) (zx : z ≠ x) (zy : z ≠ y) :
    D.rank (t+1) z = D.rank t z := by
  cases h : D.back
  · unfold rank
    rw [D.forward_stamp h,D.forward_stamp h]
    exact D.w.unchanged ((D.forward_step h e.1).mp e) zx zy
  · have ht := e.1
    have eq := D.w.unchanged ((D.backward_step h ht).mp e) zy zx
    unfold len at ht
    rw [show D.b-(t+1)+1 = D.b-t by omega] at eq
    unfold rank
    rw [D.back_stamp h,D.back_stamp h]
    exact eq.symm

theorem stays_reversed (tj : t ≤ j) (jk : j ≤ k) (hi : k ≤ D.len)
    (r : D.R t x y) (q : D.R j y x) : D.R k y x := by
  have l := D.bounds (tj.trans (jk.trans hi))
  have m := D.bounds (jk.trans hi)
  have n := D.bounds hi
  have := D.short
  cases h : D.back
  · simp only [R,D.forward_stamp h] at r q l m n ⊢
    exact D.w.stays_reversed (by omega) (by omega) (by omega) r q
  · refine (D.total k (D.domain q).1 (D.domain q).2 (D.ne q)).resolve_right ?_
    intro p
    simp only [R,D.back_stamp h] at p r q l m n
    exact D.w.asymm r (D.w.stays_reversed (by omega) (by omega) (by omega) p q)

theorem before (e : D.step j x y) (tj : t ≤ j) : D.R t x y := by
  have := e.1
  refine (D.total t (D.domain e.2.1).1 (D.domain e.2.1).2 (D.ne e.2.1)).resolve_right ?_
  intro r
  exact D.asymm e.2.2 (D.stays_reversed tj (Nat.le_succ j) this r e.2.1)

theorem after (e : D.step t x y) (tj : t < j) (hi : j ≤ D.len) : D.R j y x :=
  D.stays_reversed (Nat.le_succ t) tj hi e.2.1 e.2.2

theorem unique (e : D.step t x y) (d : D.step j x y) : t = j := by
  rcases lt_trichotomy t j with lt|eq|lt
  · exact (D.asymm d.2.1 (D.after e lt d.1.le)).elim
  · exact eq
  · exact (D.asymm e.2.1 (D.after d lt e.1.le)).elim

theorem change (tj : t ≤ j) (hi : j ≤ D.len)
    (r : D.R t x y) (q : D.R j y x) : ∃ i, t ≤ i ∧ i < j ∧ D.step i x y := by
  obtain ⟨n,⟨l,k⟩,min⟩ := firstHit (fun i => t ≤ i ∧ D.R i y x) ⟨j,tj,q⟩
  have u := min j ⟨tj,q⟩
  have lt : t < n := by
    apply Nat.lt_of_not_ge
    intro g
    have eq := Nat.le_antisymm g l
    rw [eq] at k
    exact D.asymm r k
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨n,by omega,by omega,by omega,?_,k⟩
    refine (D.total n (D.domain r).1 (D.domain r).2 (D.ne r)).resolve_right ?_
    intro e
    have := min n ⟨by omega,e⟩
    omega

theorem meets_of_change (tj : t ≤ j) (hi : j ≤ D.len)
    (r : D.R t x y) (q : D.R j y x) : D.meets x y := by
  obtain ⟨_,_,_,e⟩ := D.change tj hi r q
  exact ⟨_,.inl e⟩

theorem no_meet (none : ¬D.meets x y) (ht : t ≤ D.len) :
    D.R t x y ↔ D.start x y := by
  constructor
  · intro r
    refine (D.total 0 (D.domain r).1 (D.domain r).2 (D.ne r)).resolve_right ?_
    intro h
    obtain ⟨i,_,_,e⟩ := D.change (Nat.zero_le t) ht h r
    exact none ⟨i,.inr e⟩
  · intro r
    refine (D.total t (D.domain r).1 (D.domain r).2 (D.ne r)).resolve_right ?_
    exact fun h => none (D.meets_of_change (Nat.zero_le t) ht r h)

theorem team_sub : D.team ⊆ s := D.w.stay_sub _ _ _

theorem in_team : x ∈ D.team ↔ x ∈ s ∧ ∀ t, t ≤ D.len → D.rank t x < 11 := by
  rw [team,D.w.mem_stay]
  refine and_congr_right' ⟨fun h t ht => h _ (D.bounds ht).1 (D.bounds ht).2,?_⟩
  intro h i lo hi
  obtain ⟨j,l,rfl⟩ := D.stamp_surj lo hi
  exact h j l

theorem low (hx : x ∈ D.team) (ht : t ≤ D.len) : D.rank t x < 11 :=
  (D.in_team.mp hx).2 t ht

theorem outsider (hx : x ∈ s) (no : x ∉ D.team) :
    ∃ t, t ≤ D.len ∧ 11 ≤ D.rank t x := by
  by_contra! h
  exact no (D.in_team.mpr ⟨hx,h⟩)

end Leg
end
end H28
