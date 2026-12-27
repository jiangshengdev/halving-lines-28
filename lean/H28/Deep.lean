module

public import H28.Shallow
public import H28.Separation
public import H28.Counting

@[expose] public section

/-! All the hypotheses of the four-gate budget follow from a 28-label sweep. -/
namespace H28
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α}

namespace Word
variable (w : Sweep s) (W : Window w.L)

private theorem four_gates {g : Nat} (pos : 1 ≤ g) (hi : g < 25) :
    hit (Shallow 25 9 g) + hit (g=11) + hit (g=12) + hit (g=13) + hit (g=14) =
      hit True := by
  unfold hit Shallow Budget.layer
  split <;> split <;> split <;> split <;> split <;> simp_all only [if_true] <;> omega

theorem deep_tick (n : s.card = 25) (t : Nat) :
    w.event (Shallow s.card 9) t + w.gate 11 t + w.gate 12 t + w.gate 13 t + w.gate 14 t =
      w.event (fun _ => True) t := by
  by_cases h : ∃ x y, w.step t x y
  · obtain ⟨x,y,e⟩ := h
    have g := w.gate_range e
    rw [n] at g ⊢
    simp only [w.gate_of_step e,w.event_of_step e]
    exact four_gates g.1 g.2
  · unfold gate event
    simp only [w.score_idle h,Nat.add_zero]

theorem deep_total (n : s.card = 25) :
    w.shallow 9 + w.gates W 11 + w.gates W 12 + w.gates W 13 + w.gates W 14 = 300 := by
  have total := w.total_events
  rw [n] at total
  have h := W.sum_ext (f:=fun t => w.event (Shallow s.card 9) t + w.gate 11 t +
      w.gate 12 t + w.gate 13 t + w.gate 14 t) (g:=w.event (fun _ => True))
      (fun t _ => w.deep_tick n t)
  rw [W.sum_add,W.sum_add,W.sum_add,W.sum_add,w.sum_shallow,
    w.sum_event W (fun _ _ _ => Iff.rfl)] at h
  unfold gates
  omega

end Word

namespace Trim
variable {w : Sweep s} (T : Trim w)

theorem budget (n : s.card = 28) :
    Budget.Deep (w.count (fun g => g=14)) (T.W.sum (T.dead (fun g => g=14)))
      (T.inner.shallow 9) (T.inner.gates T.W 11) (T.inner.gates T.W 12)
      (T.inner.gates T.W 13) (T.inner.gates T.W 14) := by
  have size : T.core.card = 25 := by rw [T.size,n]
  have center := T.central (m:=14) n (by decide)
  have gate := T.inner.gate_lower T.W (k:=11) (by omega)
  exact ⟨center.1,center.2,T.inner.s9 size,T.inner.deep_total T.W size,by omega,
    T.inner.gates_separated T.W 13⟩

end Trim

/-- Necessary conditions on the 25-label word, with the actual cuts included. -/
structure Critical (w : Sweep s) (W : Window w.L) : Prop where
  size : s.card = 25
  low : w.gates W 11 ≤ 9
  middle : w.gates W 13 = 61
  many : 119 ≤ w.gates W 12 + w.gates W 13 + w.gates W 14

theorem critical_of_large (w : Sweep s) (n : s.card = 28)
    (large : 64 ≤ w.count (fun g => g=14)) :
    w.count (fun g => g=14) = 64 ∧ ∃ T : Trim w, Critical T.inner T.W := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  obtain ⟨eq,_,m,l,h,_⟩ := Budget.deep (T.budget n) large
  exact ⟨eq,T,by exact ⟨by rw [T.size,n],l,m,h⟩⟩

theorem word_upper64 (w : Sweep s) (n : s.card = 28) : w.count (fun g => g=14) ≤ 64 := by
  by_cases large : 64 ≤ w.count (fun g => g=14)
  · exact (critical_of_large w n large).1.le
  · omega

namespace Critical

variable {w : Sweep s} {W : Window w.L} (C : Critical w W)
include C

theorem population :
    ((w.stay₀ W 11).card + (w.stay₁ W 11).card + (w.stay₂ W 11).card = 24 ∧ w.gates W 11 = 9) ∨
    ((w.stay₀ W 11).card + (w.stay₁ W 11).card + (w.stay₂ W 11).card = 25 ∧ 8 ≤ w.gates W 11) := by
  have n := C.size
  obtain ⟨a,b⟩ := w.stay_budget W (k:=11) (by omega)
  exact Budget.free_bound C.low (by omega) (by omega)

end Critical
end
end H28
