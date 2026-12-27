module

public import Std

@[expose] public section

/-!
Three poles without a general-position-in-time assumption.  Positions are zero based,
and idle transitions are allowed. A cut is the time *before* the transition at a mark.
The three chosen intervals are [a,b), [b+L,c+L), [c,a+L). All side tests concern the
state *after* the transition. Thus a simultaneous crossing, which is deleted in any case,
requires no fictitious swap or extra label. If a = b, the first interval is empty.
-/

namespace H28

theorem firstHit (P : Nat → Prop) (found : ∃ t, P t) :
    ∃ t, P t ∧ ∀ u, P u → t ≤ u := by
  obtain ⟨t, ht⟩ := found
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : ∃ u, u < t ∧ P u
    · obtain ⟨u, hu, hp⟩ := h
      exact ih u hu hp
    · exact ⟨t, ht, fun u hu => Nat.le_of_not_gt (fun hlt => h ⟨u, hlt, hu⟩)⟩

/-- Consequences of the order axioms used in selecting three labels. -/
structure Motion (α : Type) where
  N : Nat
  L : Nat
  active : α → Prop
  pos : Nat → α → Nat
  size : 5 ≤ N
  length : 0 < L
  first : ∀ s, ∃ p, active p ∧ pos s p = 0
  mirror : ∀ p, active p → ∀ t, pos t p + pos (t + L) p + 1 = N
  speed : ∀ p, active p → ∀ t, pos (t+1) p ≤ pos t p + 1
  sweep : ∀ p, active p → ∀ s, pos s p = 0 →
      ∀ t u, s ≤ t → t ≤ u → u ≤ s + L → pos t p ≤ pos u p

namespace Motion

variable {α : Type} (f : Motion α)

def Mark (p : α) (t : Nat) : Prop :=
  f.active p ∧ f.pos t p + 1 = f.N / 2 ∧ f.pos (t+1) p = f.N / 2 ∧
  ∃ s, s ≤ t ∧ t < s + f.L ∧ f.pos s p = 0

theorem repeat_pos {p : α} (hp : f.active p) (t : Nat) :
    f.pos (t + f.L + f.L) p = f.pos t p := by
  have h := f.mirror p hp t
  have k := f.mirror p hp (t+f.L)
  omega

/-- The first label cannot cross at the first or the last transition of this half. -/
theorem mark_inside (s : Nat) :
    ∃ p t, f.Mark p t ∧ s < t ∧ t+1 < s+f.L := by
  obtain ⟨p, hp, hs⟩ := f.first s
  have hn := f.size
  have hEnd := f.mirror p hp s
  obtain ⟨u, ⟨hu, hit⟩, least⟩ :=
    firstHit (fun u => s ≤ u ∧ f.N/2 ≤ f.pos u p) ⟨s+f.L, by omega, by omega⟩
  have lt : s < u := by
    apply Nat.lt_of_not_ge
    intro h
    have eq : u = s := by omega
    rw [eq, hs] at hit
    omega
  have hu' := least (s+f.L) ⟨by omega, by omega⟩
  obtain _ | t := u
  · omega
  have low : f.pos t p < f.N/2 :=
    Nat.lt_of_not_ge (fun h => by have := least t ⟨by omega, h⟩; omega)
  have speed := f.speed p hp t
  have hi : f.pos (t+1) p = f.N/2 := by omega
  have lo : f.pos t p + 1 = f.N/2 := by omega
  have left : s < t := by
    apply Nat.lt_of_not_ge
    intro h
    have eq : t = s := by omega
    rw [eq, hs] at lo
    omega
  have right : t+1 < s+f.L := by
    apply Nat.lt_of_not_ge
    intro h
    have eq : t+1 = s+f.L := by omega
    rw [eq] at hi
    omega
  exact ⟨p, t, ⟨hp, lo, hi, s, by omega, by omega, hs⟩, left, right⟩

/-- From just after its mark through the antipodal state, a pole is never in the
first floor(N/2) slots. The central slot for odd N is allowed. -/
theorem after {p : α} {t : Nat} (mark : f.Mark p t)
    {u : Nat} (left : t < u) (right : u ≤ t+f.L) : f.N/2 ≤ f.pos u p := by
  obtain ⟨hp, lo, hi, s, st, ts, hs⟩ := mark
  by_cases h : u ≤ s+f.L
  · exact hi ▸ f.sweep p hp s hs (t+1) u (by omega) left h
  · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show f.L ≤ u by omega)
    have small := f.sweep p hp s hs v t (by omega) (by omega) (by omega)
    have rev := f.mirror p hp v
    have e : u = v+f.L := by omega
    rw [e]
    omega

theorem before {p : α} {t : Nat} (mark : f.Mark p t)
    {u : Nat} (left : t < u+f.L) (right : u ≤ t) : f.pos u p + f.N/2 < f.N := by
  have h := f.after mark left (show u+f.L ≤ t+f.L by omega)
  have k := f.mirror p mark.1 u
  omega

theorem repeat_mark {p : α} {t : Nat} (mark : f.Mark p t) :
    f.Mark p (t+f.L+f.L) := by
  obtain ⟨hp, lo, hi, s, st, ts, hs⟩ := mark
  refine ⟨hp, ?_, ?_, s+f.L+f.L, by omega, by omega, ?_⟩
  · rw [f.repeat_pos hp, lo]
  · rw [show t+f.L+f.L+1 = t+1+f.L+f.L by omega, f.repeat_pos hp, hi]
  · rw [f.repeat_pos hp, hs]

theorem separated {p q : α} {t u : Nat} (ht : f.Mark p t) (hu : f.Mark q u)
    (lt : t < u) (small : u < t+f.L+f.L) : p ≠ q := by
  rintro rfl
  by_cases h : u ≤ t+f.L
  · have a := f.after ht lt h
    have b := hu.2.1
    omega
  · have a := f.after hu small (show t+f.L+f.L ≤ u+f.L by omega)
    have b := (f.repeat_mark ht).2.1
    omega

structure Cuts where
  a : Nat
  b : Nat
  c : Nat
  p : α
  q : α
  r : α
  ab : a ≤ b
  bc : b < c
  ca : c < a+f.L
  hp : f.Mark p a
  hq : f.Mark q (b+f.L)
  hr : f.Mark r c

/-- Select d = b+L as the first mark at or past the antipode of a. Applying
mark_inside at b+1 supplies the third mark strictly between b and d. Minimality
of d improves its upper endpoint to a+L, including when d = a+L. -/
theorem cuts_exist : Nonempty f.Cuts := by
  obtain ⟨p, a, hp, _, _⟩ := f.mark_inside 0
  obtain ⟨x, v, hx, hv, _⟩ := f.mark_inside (a+f.L)
  obtain ⟨d, ⟨hd, ⟨q, hq⟩⟩, first⟩ := firstHit
    (fun d => a+f.L ≤ d ∧ ∃ q, f.Mark q d) ⟨v, by omega, x, hx⟩
  obtain ⟨b, he⟩ := Nat.exists_eq_add_of_le (show f.L ≤ d by omega)
  have hb : d = b+f.L := by omega
  obtain ⟨r, c, hr, hc, hc'⟩ := f.mark_inside (b+1)
  have ca : c < a+f.L := by
    apply Nat.lt_of_not_ge
    intro h
    have := first c ⟨h, r, hr⟩
    omega
  exact ⟨⟨a, b, c, p, q, r, by omega, by omega, ca, hp, hb ▸ hq, hr⟩⟩

namespace Cuts
variable {f} (D : f.Cuts)

theorem different : D.p ≠ D.q ∧ D.p ≠ D.r ∧ D.q ≠ D.r := by
  have h := D.ab
  have h' := D.bc
  have h'' := D.ca
  exact ⟨f.separated D.hp D.hq (by omega) (by omega),
    f.separated D.hp D.hr (by omega) (by omega),
    Ne.symm (f.separated D.hr D.hq (by omega) (by omega))⟩

/-- The unique left pole is r in the first arc. -/
theorem first_arc {t : Nat} (ha : D.a ≤ t) (hb : t < D.b) :
    f.N/2 ≤ f.pos (t+1) D.p ∧ f.N/2 ≤ f.pos (t+1) D.q ∧
    f.pos (t+1) D.r + f.N/2 < f.N := by
  have bc := D.bc
  have ca := D.ca
  refine ⟨f.after D.hp (by omega) (by omega), ?_, f.before D.hr (by omega) (by omega)⟩
  rw [← f.repeat_pos D.hq.1 (t+1)]
  exact f.after D.hq (by omega) (by omega)

/-- Read the antipode of the middle interval. The unique left pole is p. -/
theorem second_arc {t : Nat} (hb : D.b ≤ t) (hc : t < D.c) :
    f.pos (t+f.L+1) D.p + f.N/2 < f.N ∧ f.N/2 ≤ f.pos (t+f.L+1) D.q ∧
    f.N/2 ≤ f.pos (t+f.L+1) D.r := by
  have ab := D.ab
  have ca := D.ca
  exact ⟨f.before (f.repeat_mark D.hp) (by omega) (by omega),
    f.after D.hq (by omega) (by omega), f.after D.hr (by omega) (by omega)⟩

/-- The unique left pole is q in the last arc. -/
theorem third_arc {t : Nat} (hc : D.c ≤ t) (ha : t < D.a+f.L) :
    f.N/2 ≤ f.pos (t+1) D.p ∧ f.pos (t+1) D.q + f.N/2 < f.N ∧
    f.N/2 ≤ f.pos (t+1) D.r := by
  have ab := D.ab
  have bc := D.bc
  exact ⟨f.after D.hp (by omega) (by omega), f.before D.hq (by omega) (by omega),
    f.after D.hr (by omega) (by omega)⟩

end Cuts
end Motion
end H28
