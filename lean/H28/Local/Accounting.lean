module

public import H28.Local.Normalize
public import H28.GateSplit

@[expose] public section

/-! Charges associated with physical gates and unordered pairs. -/
namespace H28.Local
open List
noncomputable section
open scoped Classical

variable {α : Type} {k : Nat} {R : α → α → Prop} {es fs : List (Move α)}
  {u v : List α} {x y : α}

def tally (F : α → α → Nat → Prop) (es : List (Move α)) :=
  es.countP fun e => decide (F e.x e.y e.gate)

variable {F G : α → α → Nat → Prop}

@[simp] theorem tally_nil (F : α → α → Nat → Prop) : tally F [] = 0 := rfl

@[simp] theorem tally_cons (e : Move α) :
    tally F (e::es) = hit (F e.x e.y e.gate) + tally F es := by
  by_cases h : F e.x e.y e.gate <;> simp [tally,h,hit, Nat.add_comm]

@[simp] theorem tally_add : tally F (es ++ fs) = tally F es + tally F fs := countP_append

theorem tally_pos : 0 < tally F es ↔ ∃ e ∈ es, F e.x e.y e.gate := by
  simp [tally,countP_pos_iff]

theorem tally_zero : tally F es = 0 ↔ ∀ e ∈ es, ¬ F e.x e.y e.gate := by
  simp [tally,countP_eq_zero]

theorem tally_mono (h : ∀ e ∈ es, F e.x e.y e.gate → G e.x e.y e.gate) :
    tally F es ≤ tally G es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [tally_cons,tally_cons]
    exact Nat.add_le_add (hit_mono (h _ mem_cons_self)) (ih fun f hf => h _ (mem_cons_of_mem _ hf))

theorem tally_trace (F : α → α → Nat → Prop) (hi : ∀ {x y g}, F x y g → k ≤ g) :
    tally F es = (trace k es).countP (fun t => decide (F t.1 t.2.1 t.2.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [tally_cons,ih]
    by_cases h : k ≤ e.gate
    · rw [trace_keep h]
      by_cases z : F e.x e.y e.gate <;> simp [z,hit,Nat.add_comm]
    · rw [trace_skip (lt_of_not_ge h),hit_no (fun z => h (hi z)),Nat.zero_add]

theorem Sim.tally_eq {E : List α} (h : Sim k E es fs)
    (hi : ∀ {x y g}, F x y g → k ≤ g) : tally F fs = tally F es := by
  rw [tally_trace F hi,tally_trace F hi,h.log]

def samePair (a b x y : α) : Prop := (a = x ∧ b = y) ∨ (a = y ∧ b = x)
def uses (a b : α) := tally (fun x y _ => samePair a b x y)

@[simp] theorem uses_nil (a b : α) : uses a b ([] : List (Move α)) = 0 := rfl

@[simp] theorem uses_cons (e : Move α) :
    uses x y (e::es) = hit (samePair x y e.x e.y) + uses x y es := tally_cons e

@[simp] theorem uses_add : uses x y (es ++ fs) = uses x y es + uses x y fs := tally_add

@[simp] theorem uses_frame (p q : List α) :
    uses x y (es.map (fun e => e.frame p q)) = uses x y es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [map_cons,uses_cons,uses_cons,ih]; rfl

@[simp] theorem uses_mirror :
    uses x y (es.map Move.mirror) = uses x y es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [map_cons,uses_cons,uses_cons,ih,hit_ext
      (show samePair x y e.mirror.x e.mirror.y ↔ samePair x y e.x e.y from or_comm)]

theorem uses_pos {e : Move α} (he : e ∈ es) (q : samePair x y e.x e.y) :
    0 < uses x y es := tally_pos.mpr ⟨_,he,q⟩

def Simple (es : List (Move α)) := ∀ x y, uses x y es ≤ 1

theorem Run.simple (h : Run u es v) (n : u.Nodup) (o : Oriented R es)
    (asym : ∀ {x y}, R x y → ¬ R y x) : Simple es := by
  intro x y
  induction h with
  | nil => simp
  | @cons e es v t ih =>
    have nd := e.perm.nodup_iff.mp n
    have ot : Oriented R es := fun f hf => o _ (mem_cons_of_mem _ hf)
    rw [uses_cons]
    by_cases m : samePair x y e.x e.y
    · have zero : uses x y es = 0 := by
        apply tally_zero.mpr
        intro f hf
        change ¬ samePair x y f.x f.y
        have before := (t.forward ot asym hf).1
        have no : ¬ Pre e.dst e.x e.y := e.after.asymm nd
        have rev : ¬ R e.y e.x := asym (o _ mem_cons_self)
        have hR := ot _ hf
        unfold samePair at *
        rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rintro (⟨a,b⟩|⟨a,b⟩)
        all_goals first
          | exact no (by rw [a,b]; exact before)
          | exact rev (by rw [a,b]; exact hR)
      rw [zero,Nat.add_zero]
      exact hit_le _
    · rw [hit_no m,Nat.zero_add]
      exact ih nd ot

theorem Run.oriented (h : Run u es v) (s : Simple es) : Oriented (Pre u) es := by
  intro f hf
  induction h with
  | nil => contradiction
  | @cons e es v t ih =>
    rcases mem_cons.mp hf with rfl|hf
    · exact f.before
    have small : Simple es := by
      intro a b
      have := s a b
      rw [uses_cons] at this
      omega
    apply e.prior (ih small hf)
    intro rev
    have := s f.x f.y
    rw [uses_cons,hit_yes (p:=samePair f.x f.y e.x e.y) (.inr rev)] at this
    have := uses_pos hf (.inl ⟨rfl,rfl⟩ : samePair f.x f.y f.x f.y)
    omega

end
end H28.Local
