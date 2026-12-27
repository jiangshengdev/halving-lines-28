module

public import H28.Window

@[expose] public section

/-! At a repeated gate one of the intervening swaps touches an adjacent gate.
The potential records whether a reversed pair is still in the two slots. -/
namespace H28.Word
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} (w : Sweep s)
variable {a b g t : Nat} {x y z : α}

def blocked (a g t : Nat) := ∃ u x y, a ≤ u ∧ u < t ∧ w.step u x y ∧
  w.rank t y + 1 = g ∧ w.rank t x = g

theorem unblockable (hi : t < a+w.L) (ev : w.step t x y) (eq : w.rank t y = g) :
    ¬ w.blocked a g t := by
  rintro ⟨u,v,z,lo,lt,e,hz,hv⟩
  have H := (w.exchange ev).1
  have zy := w.rank_inj t (w.domain e.1).2 (w.domain ev.1).1 (by omega)
  have vx := w.rank_inj t (w.domain e.1).1 (w.domain ev.1).2 (by omega)
  subst v z
  exact w.reduced lt (by omega) e ev

theorem blocked_next (lo : a ≤ t) (ev : w.step t x y) (eq : w.rank t y = g) :
    w.blocked a g (t+1) := by
  obtain ⟨_,_,_⟩ := w.exchange ev
  exact ⟨t,x,y,lo,by omega,ev,by omega,by omega⟩

theorem gate_of_step (ev : w.step t x y) (g : Nat) :
    w.gate g t = hit (w.rank t y = g) := w.event_of_step ev _

theorem gate_yes (ev : w.step t x y) (eq : w.rank t y = g) :
    w.gate g t = 1 := (w.gate_of_step ev g).trans (hit_yes eq)

theorem gate_iff : w.gate g t = 1 ↔ ∃ x y, w.step t x y ∧ w.rank t y = g := by
  refine ⟨fun h => ?_, fun ⟨x,y,ev,e⟩ => w.gate_yes ev e⟩
  by_contra nh
  exact Nat.one_ne_zero (h.symm.trans (hit_no nh))

theorem gate_le (g t : Nat) : w.gate g t ≤ 1 := hit_le _

theorem slot_quiet (hx : x ∈ s) (left : w.gate (w.rank t x) t ≠ 1)
    (right : w.gate (w.rank t x+1) t ≠ 1) : w.rank (t+1) x = w.rank t x := by
  rcases Nat.lt_trichotomy (w.rank (t+1) x) (w.rank t x) with h|h|h
  · obtain ⟨y,ev⟩ := w.falling_step hx t h
    exact (left (w.gate_yes ev rfl)).elim
  · exact h
  · obtain ⟨y,ev⟩ := w.rising_step hx t h
    exact (right (w.gate_yes ev (w.exchange ev).1)).elim

theorem blocked_stays (h : w.blocked a g t)
    (left : w.gate (g-1) t ≠ 1) (mid : w.gate g t ≠ 1) (right : w.gate (g+1) t ≠ 1) :
    w.blocked a g (t+1) := by
  obtain ⟨u,x,y,lo,lt,ev,hy,hx⟩ := h
  have x' := w.slot_quiet (w.domain ev.1).1 (t:=t) (by rwa [hx]) (by rwa [hx])
  have y' := w.slot_quiet (w.domain ev.1).2 (t:=t)
    (by rwa [show w.rank t y = g-1 by omega]) (by rwa [hy])
  exact ⟨u,x,y,lo,by omega,ev,by omega,by omega⟩

theorem separation (ab : a ≤ b) (short : b ≤ a+w.L) (g : Nat) :
    span a b (w.gate g) ≤ span a b (w.gate (g-1)) + span a b (w.gate (g+1)) + 1 := by
  have sep : ∀ t, a ≤ t → t < b →
      hit (w.blocked a g t) + w.gate g t ≤
      hit (w.blocked a g (t+1)) + (w.gate (g-1) t + w.gate (g+1) t) := by
    intro t lo hi
    by_cases mid : w.gate g t = 1
    · obtain ⟨x,y,e,eq⟩ := w.gate_iff.mp mid
      rw [hit_no (w.unblockable (by omega : t < a+w.L) e eq),
        hit_yes (w.blocked_next lo e eq), mid]
      omega
    have := w.gate_le g t
    have := hit_le (w.blocked a g t)
    by_cases h : w.blocked a g t
    · by_cases l : w.gate (g-1) t = 1
      · omega
      by_cases r : w.gate (g+1) t = 1
      · omega
      rw [hit_yes (w.blocked_stays h l mid r)]
      omega
    · rw [hit_no h]; omega
  have h := span.separate (h:=fun t => hit (w.blocked a g t)) (f:=w.gate g)
    (g:=fun t => w.gate (g-1) t + w.gate (g+1) t) ab sep
  simp only [span.add ab] at h
  have := hit_le (w.blocked a g b)
  omega

theorem gates_separated (W : Window w.L) (g : Nat) :
    w.gates W g ≤ w.gates W (g-1) + w.gates W (g+1) + 3 := by
  have := w.separation W.ab W.short.1 g
  have := w.separation (Nat.add_le_add_right W.bc w.L) W.short.2.1 g
  have := w.separation W.ca W.short.2.2 g
  unfold gates Window.sum
  omega

end
end H28.Word
