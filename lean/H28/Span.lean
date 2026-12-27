module

public import Std

@[expose] public section

/-! Half-open sums with idle ticks. A simple recursion avoids any assumptions about
the boundedness of functions outside the interval. -/
namespace H28

theorem along {a b : Nat} (ab : a ≤ b) (P : Nat → Prop)
    (start : P a) (step : ∀ t, a ≤ t → t < b → P t → P (t+1)) : P b := by
  suffices h : ∀ j, a+j ≤ b → P (a+j) by
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le ab
    rw [e]
    exact h j (by omega)
  intro j
  induction j with
  | zero => exact fun _ => start
  | succ j ih => exact fun h => step (a+j) (by omega) h (ih (by omega))

def accum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => accum f t + f t

def span (a b : Nat) (f : Nat → Nat) := accum f b - accum f a

namespace span
variable {a b c : Nat} {f g h : Nat → Nat}

theorem mono_acc (f : Nat → Nat) (ab : a ≤ b) : accum f a ≤ accum f b := by
  refine along ab (fun t => accum f a ≤ accum f t) (Nat.le_refl _) ?_
  intro t _ _ ih
  rw [accum]
  omega

@[simp] theorem same (a : Nat) (f : Nat → Nat) : span a a f = 0 := Nat.sub_self _

theorem succ (ab : a ≤ b) (f : Nat → Nat) : span a (b+1) f = span a b f + f b := by
  have := mono_acc f ab
  unfold span
  rw [accum]
  omega

@[simp] theorem one (a : Nat) (f : Nat → Nat) : span a (a+1) f = f a := by
  rw [succ (Nat.le_refl _), same, Nat.zero_add]

theorem join (ab : a ≤ b) (bc : b ≤ c) (f : Nat → Nat) :
    span a b f + span b c f = span a c f := by
  have := mono_acc f ab
  have := mono_acc f bc
  unfold span
  omega

theorem ext (ab : a ≤ b) (eq : ∀ t, a ≤ t → t < b → f t = g t) :
    span a b f = span a b g := by
  refine along ab (fun t => span a t f = span a t g) (by simp) ?_
  intro t lo hi ih
  rw [succ lo, succ lo, ih, eq t lo hi]

theorem mono (ab : a ≤ b) (le : ∀ t, a ≤ t → t < b → f t ≤ g t) :
    span a b f ≤ span a b g := by
  refine along ab (fun t => span a t f ≤ span a t g) (by simp) ?_
  intro t lo hi ih
  rw [succ lo, succ lo]
  exact Nat.add_le_add ih (le t lo hi)

theorem add (ab : a ≤ b) (f g : Nat → Nat) :
    span a b (fun t => f t + g t) = span a b f + span a b g := by
  refine along ab (fun t => span a t (fun u => f u + g u) = span a t f + span a t g) (by simp) ?_
  intro t lo _ ih
  rw [succ lo, succ lo, succ lo, ih]
  omega

theorem zero (ab : a ≤ b) (hz : ∀ t, a ≤ t → t < b → f t = 0) :
    span a b f = 0 := by
  refine along ab (fun t => span a t f = 0) (same a f) ?_
  intro t lo hi ih
  rw [succ lo, hz t lo hi, ih]

theorem shift (ab : a ≤ b) (d : Nat) (f : Nat → Nat) :
    span (a+d) (b+d) f = span a b (fun t => f (t+d)) := by
  refine along ab (fun t => span (a+d) (t+d) f = span a t (fun u => f (u+d))) (by simp) ?_
  intro t lo _ ih
  rw [show t+1+d=t+d+1 by omega, succ (Nat.add_le_add_right lo d), succ lo, ih]

theorem period {L : Nat} (per : ∀ t, f (t+L) = f t) (a : Nat) :
    span a (a+L) f = span 0 L f := by
  induction a with
  | zero => rw [Nat.zero_add]
  | succ a ih =>
    change span (a+1) (a+1+L) f = span 0 L f
    have x := join (show a ≤ a+1 by omega) (show a+1 ≤ a+1+L by omega) f
    have y := join (show a ≤ a+L by omega) (show a+L ≤ a+L+1 by omega) f
    rw [one] at x
    rw [one, per, ih] at y
    rw [show a+1+L=a+L+1 by omega] at x ⊢
    omega

theorem telescope (ab : a ≤ b) (change : ∀ t, a ≤ t → t < b → h t + f t = h (t+1) + g t) :
    h a + span a b f = h b + span a b g := by
  refine along ab (fun t => h a + span a t f = h t + span a t g) (by simp) ?_
  intro t lo hi ih
  rw [succ lo, succ lo]
  have := change t lo hi
  omega

theorem increase (ab : a ≤ b) (change : ∀ t, a ≤ t → t < b → h t + f t = h (t+1)) :
    h a + span a b f = h b := by
  refine along ab (fun t => h a + span a t f = h t) (by simp) ?_
  intro t lo hi ih
  rw [succ lo, ← Nat.add_assoc, ih, change t lo hi]

theorem deficit (ab : a ≤ b) (change : ∀ t, a ≤ t → t < b → h t ≤ h (t+1) + f t) :
    h a ≤ h b + span a b f := by
  refine along ab (fun t => h a ≤ h t + span a t f) (by simp) ?_
  intro t lo hi ih
  rw [succ lo]
  have := change t lo hi
  omega

theorem separate (ab : a ≤ b) (sep : ∀ t, a ≤ t → t < b → h t + f t ≤ h (t+1) + g t) :
    h a + span a b f ≤ h b + span a b g := by
  refine along ab (fun t => h a + span a t f ≤ h t + span a t g) (by simp) ?_
  intro t lo hi ih
  rw [succ lo, succ lo]
  have := sep t lo hi
  omega

end span

noncomputable section
open scoped Classical

def hit (p : Prop) : Nat := if p then 1 else 0

theorem hit_yes {p : Prop} (hp : p) : hit p = 1 := if_pos hp
theorem hit_no {p : Prop} (hp : ¬p) : hit p = 0 := if_neg hp
theorem hit_le (p : Prop) : hit p ≤ 1 := by unfold hit; split <;> omega
theorem hit_mono {p q : Prop} (h : p → q) : hit p ≤ hit q := by
  by_cases hp : p
  · rw [hit_yes hp, hit_yes (h hp)]; omega
  · rw [hit_no hp]; omega

theorem hit_ext {p q : Prop} (h : p ↔ q) : hit p = hit q := congrArg hit (propext h)

theorem span.single_hit {a b : Nat} (ab : a ≤ b) {P : Nat → Prop}
    (only : ∀ t u, a ≤ t → t < u → u < b → P t → P u → False) :
    span a b (fun t => hit (P t)) ≤ 1 := by
  refine along ab (fun n => span a n (fun t => hit (P t)) ≤ 1) (by simp) ?_
  intro t lo hi ih
  rw [span.succ lo]
  by_cases h : P t
  · have z : span a t (fun j => hit (P j)) = 0 :=
      span.zero lo fun j l r => hit_no (fun hh => only j t l r hi hh h)
    rw [z, hit_yes h]; omega
  · rw [hit_no h, Nat.add_zero]
    exact ih

end
end H28
