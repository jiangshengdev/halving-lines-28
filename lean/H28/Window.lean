module

public import H28.Events

@[expose] public section

/-!
Arc bookkeeping for a selected half-period. Using half-open sums keeps the
identity valid even when adjacent endpoints coincide. Every endpoint state
and the next starting state are antipodes.
-/

namespace H28

structure Window (L : Nat) where
  a : Nat
  b : Nat
  c : Nat
  ab : a ≤ b
  bc : b ≤ c
  ca : c ≤ a+L

namespace Window
variable {L : Nat} (W : Window L)

def covers (t : Nat) := W.a ≤ t ∧ t < W.b ∨ W.b+L ≤ t ∧ t < W.c+L ∨ W.c ≤ t ∧ t < W.a+L

def sum (f : Nat → Nat) :=
  span W.a W.b f + span (W.b+L) (W.c+L) f + span W.c (W.a+L) f

theorem sum_mono {f g : Nat → Nat} (h : ∀ t, W.covers t → f t ≤ g t) :
    W.sum f ≤ W.sum g := by
  exact Nat.add_le_add (Nat.add_le_add
    (span.mono W.ab (fun t l r => h t (.inl ⟨l,r⟩)))
    (span.mono (Nat.add_le_add_right W.bc L) (fun t l r => h t (.inr (.inl ⟨l,r⟩)))))
    (span.mono W.ca (fun t l r => h t (.inr (.inr ⟨l,r⟩))))

theorem sum_ext {f g : Nat → Nat} (h : ∀ t, W.covers t → f t = g t) :
    W.sum f = W.sum g :=
  Nat.le_antisymm (W.sum_mono fun t x => (h t x).le) (W.sum_mono fun t x => (h t x).ge)

theorem sum_add (f g : Nat → Nat) : W.sum (fun u => f u + g u) = W.sum f + W.sum g := by
  unfold sum
  rw [span.add W.ab, span.add (Nat.add_le_add_right W.bc L), span.add W.ca]
  omega

theorem sum_period {f : Nat → Nat} (per : ∀ t, f (t+L) = f t) : W.sum f = span 0 L f := by
  unfold sum
  rw [span.shift W.bc, span.ext W.bc (fun t _ _ => per t), span.join W.ab W.bc,
    span.join (W.ab.trans W.bc) W.ca, span.period per]

theorem short :
    W.b ≤ W.a+L ∧ W.c+L ≤ W.b+L+L ∧ W.a+L ≤ W.c+L := by
  have := W.ab
  have := W.bc
  have := W.ca
  omega

end Window

namespace Word

variable {α : Type} {s : Finset α} (w : Sweep s) (W : Window w.L)
noncomputable section
open scoped Classical

def gates (W : Window w.L) (i : Nat) := W.sum (w.gate i)

theorem sum_event {P : Nat → Prop} (sym : SymGate s.card P) :
    W.sum (w.event P) = w.count P := W.sum_period (w.event_mirror sym)

theorem sum_shallow (k : Nat) :
    W.sum (w.event (Shallow s.card k)) = w.shallow k := w.sum_event W (sym_shallow _ _)

theorem sum_pair (p q : α) : W.sum (w.pair p q) ≤ 1 := by
  have h : ∀ t, w.pair p q (t+w.L) = w.pair p q t := by
    unfold pair
    apply w.score_mirror
    intro x y i _ _
    exact or_comm
  rw [W.sum_period h]
  simpa only [Nat.zero_add] using w.pair_once 0 p q

theorem sum_pole {p : α} (hp : p ∈ s) (extreme : ∃ t, w.rank t p = 0)
    {k : Nat} (room : 2*k+4 ≤ s.card) :
    W.sum (w.atPole p (Shallow s.card k)) = 2*(k+1) := by
  rw [W.sum_period (w.atPole_mirror p (sym_shallow _ _))]
  simpa only [Nat.zero_add] using w.shallow_pole hp extreme room 0

theorem sum_central_pole {p : α} (hp : p ∈ s) (extreme : ∃ t, w.rank t p = 0)
    {m : Nat} (size : s.card = 2*m) (pos : 1 ≤ m) :
    W.sum (w.atPole p (fun i => i=m)) = 1 := by
  have sym : SymGate s.card (fun i => i=m) := size.symm ▸ sym_middle m
  rw [W.sum_period (w.atPole_mirror p sym)]
  simpa only [Nat.zero_add] using w.central_pole hp extreme size pos 0

end
end Word
end H28
