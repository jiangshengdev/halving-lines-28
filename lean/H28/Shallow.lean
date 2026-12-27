module

public import H28.Deletion
public import H28.Stay

@[expose] public section

/-!
A universal shallow-edge recurrence on the original half-period, valid on
any restriction. There is no hypothesis on realizability, hull or total crossings.
-/
namespace H28
noncomputable section
open scoped Classical

variable {α : Type} {s : Finset α}

def under (n k i : Nat) := 2 ≤ k ∧ Shallow n (k-2) i

theorem sym_under (n k : Nat) : SymGate n (under n k) := by
  intro i lo hi
  exact and_congr_right' (sym_shallow _ _ i lo hi)

namespace Trim
variable {w : Sweep s} (T : Trim w) {k t : Nat}

theorem shallow_charge (room : 2*k+4 ≤ s.card) :
    6*k+3 ≤ T.W.sum (T.dead (Shallow s.card k)) := by
  have h := (T.costs (Shallow s.card k)).2
  unfold charges at h
  rw [T.W.sum_add,T.W.sum_add,w.sum_pole T.W T.hp T.fp room,w.sum_pole T.W T.hq T.fq room,
    w.sum_pole T.W T.hr T.fr room] at h
  omega

theorem shallow_tick (room : 2*k+4 ≤ s.card) (pos : 1 ≤ k) (cov : T.W.covers t) :
    T.inner.event (under T.core.card k) t + T.inner.gate k t ≤ T.live (Shallow s.card k) t := by
  by_cases h : ∃ x y, T.inner.step t x y
  · obtain ⟨x,y,e⟩ := h
    rw [T.live_step e,Word.gate,T.inner.event_of_step e,T.inner.event_of_step e,T.size]
    have lift := T.lift cov e
    have sep := (Budget.separate room pos).2
    by_cases g : T.inner.rank t y = k
    · have off : ¬under (s.card-3) k (T.inner.rank t y) := by
        rintro ⟨lo,low⟩
        rw [g] at low
        exact Nat.not_le_of_lt (sep lo) low
      rw [hit_yes g,hit_no off,Nat.zero_add]
      exact le_of_eq (hit_yes (p:=Shallow s.card k (w.rank t y)) (lift.shallow room pos (.inr g))).symm
    · rw [hit_no g,Nat.add_zero]
      exact hit_mono (fun p => lift.shallow room pos (.inl p))
  · unfold Word.gate Word.event
    rw [T.inner.score_idle h,T.inner.score_idle h]
    exact Nat.zero_le _

theorem recurrence (room : 2*k+4 ≤ s.card) (pos : 1 ≤ k) :
    6*k+3 + T.inner.count (under T.core.card k) + T.inner.gates T.W k ≤ w.shallow k := by
  have h := T.W.sum_mono
    (f:=fun t => T.inner.event (under T.core.card k) t + T.inner.gate k t)
    (g:=T.live (Shallow s.card k)) (fun _ cov => T.shallow_tick room pos cov)
  erw [T.W.sum_add,T.inner.sum_event T.W (sym_under _ k)] at h
  have d := T.shallow_charge room
  unfold Word.shallow Word.gates
  rw [T.total (sym_shallow _ _)]
  rw [Nat.add_assoc, Nat.add_comm (6*k+3)]
  exact Nat.add_le_add h d

theorem recurrence_step (room : 2*k+4 ≤ s.card) (pos : 2 ≤ k) :
    6*k+3 + T.inner.shallow (k-2) + (3*k-(s.card-3)) ≤ w.shallow k := by
  have h := T.recurrence room (by omega)
  have eq : under T.core.card k = Shallow T.core.card (k-2) := by
    funext i
    exact propext ⟨And.right,fun a => ⟨pos,a⟩⟩
  rw [eq] at h
  have fit : 2*k ≤ T.core.card := by rw [T.size]; omega
  have b := T.inner.gate_lower T.W fit
  rw [T.size] at b
  change 6*k+3 + T.inner.count (Shallow T.core.card (k-2)) + _ ≤ _
  omega

end Trim

namespace Word
variable (w : Sweep s)

theorem s1 (n : s.card = 13) : 9 ≤ w.shallow 1 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have := T.recurrence (k:=1) (by omega) (by decide)
  omega

theorem s3 (n : s.card = 16) : 30 ≤ w.shallow 3 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have h := T.recurrence_step (k:=3) (by omega) (by decide)
  simp only [Nat.reduceSub] at h
  have := T.inner.s1 (by rw [T.size,n])
  omega

theorem s5 (n : s.card = 19) : 63 ≤ w.shallow 5 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have h := T.recurrence_step (k:=5) (by omega) (by decide)
  simp only [Nat.reduceSub] at h
  have := T.inner.s3 (by rw [T.size,n])
  omega

theorem s7 (n : s.card = 22) : 110 ≤ w.shallow 7 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have h := T.recurrence_step (k:=7) (by omega) (by decide)
  simp only [Nat.reduceSub] at h
  have := T.inner.s5 (by rw [T.size,n])
  omega

theorem s9 (n : s.card = 25) : 172 ≤ w.shallow 9 := by
  obtain ⟨T⟩ := Trim.exists_of_size w (by omega)
  have h := T.recurrence_step (k:=9) (by omega) (by decide)
  simp only [Nat.reduceSub] at h
  have := T.inner.s7 (by rw [T.size,n])
  omega

end Word
end
end H28
