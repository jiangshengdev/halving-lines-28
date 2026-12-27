module

public import H28.Local.Plan

@[expose] public section

/-!
The directed log is ordered in time. Erasing smaller gates does not erase
information about repeat exits or the identity of either participant.
-/
namespace H28.Local
open List
variable {α : Type} {k : Nat} {e d : Move α} {es fs gs : List (Move α)}
  {E : List α} {x y : α}

def trace (k : Nat) (es : List (Move α)) : List (α × α × Nat) :=
  es.filterMap (fun e => if k ≤ e.gate then some (e.x,e.y,e.gate) else none)

def exits (k : Nat) (es : List (Move α)) : List α :=
  es.filterMap (fun e => if e.gate = k then some e.x else none)

def enters (k : Nat) (es : List (Move α)) : List α :=
  es.filterMap (fun e => if e.gate = k then some e.y else none)

@[simp] theorem trace_append : trace k (es ++ fs) = trace k es ++ trace k fs :=
  filterMap_append
theorem trace_skip (lo : e.gate < k) : trace k (e::es) = trace k es := by
  simp [trace, Nat.not_le.mpr lo]
theorem trace_keep (hi : k ≤ e.gate) :
    trace k (e::es) = (e.x,e.y,e.gate) :: trace k es := by simp [trace,hi]
theorem trace_empty (lo : ∀ e ∈ es, e.gate < k) : trace k es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [trace_skip (lo e mem_cons_self)]
    exact ih (fun z hz => lo z (mem_cons_of_mem _ hz))

theorem exits_skip (h : e.gate ≠ k) : exits k (e::es) = exits k es := by simp [exits,h]
theorem exits_keep (h : e.gate = k) : exits k (e::es) = e.x :: exits k es := by simp [exits,h]
theorem enters_skip (h : e.gate ≠ k) : enters k (e::es) = enters k es := by simp [enters,h]
theorem enters_keep (h : e.gate = k) : enters k (e::es) = e.y :: enters k es := by simp [enters,h]

theorem mem_exits : x ∈ exits k es ↔ ∃ e ∈ es, e.gate = k ∧ e.x = x := by
  simp [exits,mem_filterMap]
theorem mem_enters : y ∈ enters k es ↔ ∃ e ∈ es, e.gate = k ∧ e.y = y := by
  simp [enters,mem_filterMap]

/-- The simulated run retains the entire high-gate log. For any new small
crossing the departing label exits and the other label is a past entrant.
At the initial state E is empty. -/
structure Sim (k : Nat) (E : List α) (es fs : List (Move α)) : Prop where
  log : trace k fs = trace k es
  small : ∀ e ∈ fs, e.gate ≤ k →
    e.x ∈ exits k es ∧ (e.y ∈ E ∨ e.y ∈ enters k es)

namespace Sim

theorem skip (h : Sim k E es fs) (lo : e.gate < k) : Sim k E (e::es) fs := by
  refine ⟨by rw [trace_skip lo,h.log],?_⟩
  rw [exits_skip (Nat.ne_of_lt lo),enters_skip (Nat.ne_of_lt lo)]
  exact h.small

theorem high (h : Sim k E es fs) (hi : k < e.gate)
    (dg : d.gate = e.gate) (dx : d.x = e.x) (dy : d.y = e.y) :
    Sim k E (e::es) (d::fs) := by
  refine ⟨?_,?_⟩
  · rw [trace_keep (show k ≤ d.gate by omega),trace_keep (Nat.le_of_lt hi),dg,dx,dy,h.log]
  rw [exits_skip (Nat.ne_of_gt hi),enters_skip (Nat.ne_of_gt hi)]
  intro f hf lo
  exact h.small f ((mem_cons.mp hf).resolve_left (by rintro rfl; omega)) lo

noncomputable section
open scoped Classical

theorem cross (eq : e.gate = k)
    (h : Sim k (E.erase e.x ++ [e.y]) es fs)
    (dg : d.gate = k) (dx : d.x = e.x) (dy : d.y = e.y)
    (bub : ∀ f ∈ gs, f.gate < k ∧ f.x = e.x ∧ f.y ∈ E) :
    Sim k E (e::es) (gs ++ d::fs) := by
  refine ⟨?_,?_⟩
  · rw [trace_append,trace_empty (fun f hf => (bub f hf).1),nil_append,trace_keep (Nat.le_of_eq dg.symm),
      trace_keep (Nat.le_of_eq eq.symm),dx,dy,dg,eq,h.log]
  rw [exits_keep eq,enters_keep eq]
  intro f hf lo
  rcases mem_append.mp hf with l|r
  · obtain ⟨_,h₁,h₂⟩ := bub f l
    exact ⟨mem_cons.mpr (.inl h₁),.inl h₂⟩
  rcases mem_cons.mp r with rfl|r
  · exact ⟨mem_cons.mpr (.inl dx),.inr (mem_cons.mpr (.inl dy))⟩
  obtain ⟨hx,hy⟩ := h.small _ r lo
  refine ⟨mem_cons_of_mem _ hx,?_⟩
  rcases hy with hy|hy
  · rcases mem_append.mp hy with a|b
    · exact .inl (erase_sublist.subset a)
    · exact .inr (mem_cons.mpr (.inl (mem_singleton.mp b)))
  · exact .inr (mem_cons_of_mem _ hy)
end

end Sim

theorem Move.split_at {p u : List α} (h : p ++ u = e.src) :
    (∃ d : Move α, e = d.frame [] u ∧ p = d.src) ∨
    (p = e.l ++ [e.x] ∧ u = e.y :: e.r) ∨
    (∃ d : Move α, e = d.frame p [] ∧ u = d.src) := by
  rcases append_eq_append_iff.mp h with ⟨a,ha,hu⟩|⟨a,ha,hu⟩
  · exact .inr (.inr ⟨⟨a,e.x,e.y,e.r⟩,by simp [frame,← ha],hu⟩)
  cases a with
  | nil =>
    rw [append_nil] at ha
    exact .inr (.inr ⟨⟨[],e.x,e.y,e.r⟩,by simp [frame,ha],hu.symm⟩)
  | cons x a =>
    obtain ⟨rfl,h'⟩ := cons.inj hu.symm
    cases a with
    | nil => exact .inr (.inl ⟨ha,h'⟩)
    | cons y a =>
      obtain ⟨rfl,eq⟩ := cons.inj h'
      change a ++ u = e.r at eq
      exact .inl ⟨⟨e.l,e.x,e.y,a⟩,by simp [frame,eq],ha⟩

end H28.Local
