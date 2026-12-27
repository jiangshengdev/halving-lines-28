module

public import H28.Ranks
public import H28.Span
public import H28.Budget

@[expose] public section

/-! Time-local indicators, antipodal invariance and the exact contribution of a pole. -/
namespace H28
open Finset
noncomputable section
open scoped Classical

def Shallow (n k g : ℕ) : Prop := Budget.layer n g ≤ k

def SymGate (n : Nat) (P : Nat → Prop) :=
  ∀ g, 1 ≤ g → g < n → (P (n-g) ↔ P g)

theorem sym_shallow (n k : Nat) : SymGate n (Shallow n k) := by
  intro g pos hi
  unfold Shallow
  rw [Budget.mirror pos hi]

theorem sym_middle (m : Nat) : SymGate (2*m) (fun i => i = m) := by
  intro g _ _
  omega

namespace Word
variable {α : Type} {s : Finset α} (w : Sweep s)
variable {x y p q : α} {t : Nat}

/-- Gate number equals the pre-swap rank of the label on the right. -/
def score (F : α → α → Nat → Prop) (t : Nat) :=
  hit (∃ x y, w.step t x y ∧ F x y (w.rank t y))

def event (P : Nat → Prop) := w.score (fun _ _ i => P i)
def gate (i : Nat) := w.event (fun g => g = i)
def count (P : Nat → Prop) := span 0 w.L (w.event P)
def shallow (k : Nat) := w.count (Shallow s.card k)
def atPole (p : α) (P : Nat → Prop) :=
  w.score (fun x y i => (p = x ∨ p = y) ∧ P i)
def pair (p q : α) := w.score (fun x y _ => (p=x ∧ q=y) ∨ (p=y ∧ q=x))

theorem score_of_step (st : w.step t x y) (F : α → α → Nat → Prop) :
    w.score F t = hit (F x y (w.rank t y)) := by
  refine hit_ext ⟨?_, fun h => ⟨x,y,st,h⟩⟩
  rintro ⟨u,v,ev,h⟩
  obtain ⟨rfl,rfl⟩ := w.single st ev
  exact h

theorem event_of_step (st : w.step t x y) (P : Nat → Prop) :
    w.event P t = hit (P (w.rank t y)) := w.score_of_step st _

theorem score_idle (h : ¬∃ x y, w.step t x y) (F : α → α → Nat → Prop) :
    w.score F t = 0 :=
  hit_no fun ⟨x,y,ev,_⟩ => h ⟨x,y,ev⟩

theorem gate_range (st : w.step t x y) :
    1 ≤ w.rank t y ∧ w.rank t y < s.card :=
  ⟨by have := (w.exchange st).1; omega, w.rank_lt_card _ (w.domain st.1).2⟩

theorem mirror_rank (st : w.step t x y) :
    w.rank (t+w.L) x = s.card - w.rank t y := by
  have := w.rank_mirror (w.domain st.1).1 t
  have := (w.exchange st).1
  omega

theorem score_mirror (F : α → α → Nat → Prop)
    (sym : ∀ x y g, 1 ≤ g → g < s.card → (F y x (s.card-g) ↔ F x y g)) (t : Nat) :
    w.score F (t+w.L) = w.score F t := by
  by_cases h : ∃ x y, w.step t x y
  · obtain ⟨x,y,ev⟩ := h
    rw [w.score_of_step ev, w.score_of_step ((w.step_mirror _ _ _).mpr ev), w.mirror_rank ev]
    exact hit_ext (sym _ _ _ (w.gate_range ev).1 (w.gate_range ev).2)
  · have nh : ¬∃ x y, w.step (t+w.L) x y :=
      fun ⟨x,y,e⟩ => h ⟨y,x,(w.step_mirror _ _ _).mp e⟩
    rw [w.score_idle h, w.score_idle nh]

theorem event_mirror {P : Nat → Prop} (sym : SymGate s.card P) (t : Nat) :
    w.event P (t+w.L) = w.event P t :=
  w.score_mirror _ (fun _ _ => sym) t

theorem count_from {P : Nat → Prop} (sym : SymGate s.card P) (a : Nat) :
    span a (a+w.L) (w.event P) = w.count P :=
  span.period (w.event_mirror sym) a

theorem atPole_mirror {P : Nat → Prop} (p : α) (sym : SymGate s.card P) (t : Nat) :
    w.atPole p P (t+w.L) = w.atPole p P t := by
  unfold atPole
  apply w.score_mirror
  intro x y g lo hi
  rw [sym _ lo hi, or_comm]

theorem atPole_first {P : Nat → Prop} {a : Nat} (hp : p ∈ s)
    (first : w.rank a p = 0) (potential : Nat → Nat)
    (diff : ∀ g, 1 ≤ g → g < s.card → potential (g-1) + hit (P g) = potential g) :
    potential 0 + span a (a+w.L) (w.atPole p P) = potential (s.card-1) := by
  have last : w.rank (a+w.L) p = s.card-1 := by
    have := w.rank_mirror hp a
    omega
  suffices e : potential (w.rank a p) + span a (a+w.L) (w.atPole p P) =
      potential (w.rank (a+w.L) p) by simpa only [first,last] using e
  apply span.increase (h:=fun t => potential (w.rank t p)) (Nat.le_add_right _ _)
  intro t lo hi
  have le := w.sweep hp first lo (show t ≤ t+1 by omega) hi
  by_cases h : w.rank t p < w.rank (t+1) p
  · obtain ⟨y,ev⟩ := w.rising_step hp t h
    have R := w.gate_range ev
    have rise := w.exchange ev
    have k := diff _ R.1 R.2
    rw [rise.1, Nat.add_sub_cancel] at k
    unfold atPole
    rw [w.score_of_step ev, rise.1, rise.2.1]
    simpa only [true_or, true_and] using k
  · have equal : w.rank (t+1) p = w.rank t p := by omega
    have null : w.atPole p P t = 0 := by
      apply hit_no
      rintro ⟨x,y,ev,(rfl|rfl),_⟩ <;>
        obtain ⟨h₁,h₂,h₃⟩ := w.exchange ev <;> omega
    rw [equal, null, Nat.add_zero]

theorem pole_weight {P : Nat → Prop} (sym : SymGate s.card P) (hp : p ∈ s)
    (extreme : ∃ t, w.rank t p = 0) (potential : Nat → Nat)
    (diff : ∀ g, 1 ≤ g → g < s.card → potential (g-1) + hit (P g) = potential g)
    (a : Nat) :
    potential 0 + span a (a+w.L) (w.atPole p P) = potential (s.card-1) := by
  obtain ⟨b,first⟩ := extreme
  have per := w.atPole_mirror p sym
  rw [span.period per a, ← span.period per b]
  exact w.atPole_first hp first potential diff

theorem shallow_pole (hp : p ∈ s) (extreme : ∃ t, w.rank t p = 0)
    {k : Nat} (room : 2*k+4 ≤ s.card) (a : Nat) :
    span a (a+w.L) (w.atPole p (Shallow s.card k)) = 2*(k+1) := by
  let pot := fun r : Nat => min r (k+1) + (r+k+2-s.card)
  have diff : ∀ g, 1 ≤ g → g < s.card →
      pot (g-1) + hit (Shallow s.card k g) = pot g := by
    intro g lo hi
    unfold pot hit Shallow Budget.layer
    split <;> omega
  have h := w.pole_weight (sym_shallow _ _) hp extreme pot diff a
  unfold pot at h
  omega

theorem central_pole (hp : p ∈ s) (extreme : ∃ t, w.rank t p = 0)
    {m : Nat} (size : s.card = 2*m) (pos : 1 ≤ m) (a : Nat) :
    span a (a+w.L) (w.atPole p (fun i => i = m)) = 1 := by
  let pot := fun r : Nat => if r < m then 0 else 1
  have diff : ∀ g, 1 ≤ g → g < s.card →
      pot (g-1) + hit (g=m) = pot g := by
    intro g lo hi
    unfold pot hit
    split <;> split <;> split <;> omega
  have sym : SymGate s.card (fun i => i = m) := size.symm ▸ sym_middle m
  have h := w.pole_weight sym hp extreme pot diff a
  have f : pot 0 = 0 := if_pos pos
  have l : pot (s.card-1) = 1 := if_neg (by omega)
  rw [f,l,Nat.zero_add] at h
  exact h

theorem pair_once (a : Nat) (p q : α) :
    span a (a+w.L) (w.pair p q) ≤ 1 := by
  apply span.single_hit (Nat.le_add_right _ _)
  rintro t u lo lt hi ⟨x,y,e,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    ⟨z,v,d,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
  all_goals first
    | exact w.reduced lt (by omega) e d
    | exact (Nat.ne_of_lt lt) (w.step_unique (s:=a) lo (by omega) (by omega) hi e d)

end Word
end
end H28
