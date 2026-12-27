module

public import H28.Events
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace H28
open Finset
noncomputable section
open scoped Classical

theorem span_filter (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    span 0 n (fun t => hit (P t)) = ((range n).filter P).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [span.succ (Nat.zero_le n), ih, range_add_one]
    by_cases p : P n
    · rw [hit_yes p, filter_insert, if_pos p, card_insert_of_notMem]
      exact fun h => notMem_range_self (mem_filter.mp h).1
    · rw [hit_no p, filter_insert, if_neg p, Nat.add_zero]

namespace Word
variable {α : Type} {s : Finset α} (w : Sweep s)

def forwardPairs (B : α → α → Prop) : Finset (α × α) :=
  ((s ×ˢ s).filter (fun p => w.R 0 p.1 p.2 ∧ B p.1 p.2))

@[simp] theorem mem_forward {B : α → α → Prop} {p : α × α} :
    p ∈ w.forwardPairs B ↔ w.R 0 p.1 p.2 ∧ B p.1 p.2 :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_product.mpr (w.domain h.1),h⟩⟩

theorem double_forward [DecidableEq α] (B : α → α → Prop) [∀ x y, Decidable (B x y)] (sym : ∀ x y, B x y ↔ B y x) :
    (s.offDiag.filter (fun p => B p.1 p.2)).card = 2*(w.forwardPairs B).card := by
  let all := s.offDiag.filter (fun p => B p.1 p.2)
  let F := fun p : α × α => w.R 0 p.1 p.2
  have hf : all.filter F = w.forwardPairs B := by
    ext p
    rw [mem_filter, w.mem_forward]
    constructor
    · exact fun h => ⟨h.2,(mem_filter.mp h.1).2⟩
    · rintro ⟨r,b⟩
      exact ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨(w.domain r).1,(w.domain r).2,w.ne r⟩,b⟩,r⟩
  have hr : (all.filter (fun p => ¬F p)).card = (w.forwardPairs B).card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro p hp
      obtain ⟨ha,hn⟩ := mem_filter.mp hp
      obtain ⟨hd,b⟩ := mem_filter.mp ha
      obtain ⟨x,y,ne⟩ := mem_offDiag.mp hd
      exact w.mem_forward.mpr ⟨(w.flip x y ne).mp hn,(sym _ _).mp b⟩
    · intro p hp
      obtain ⟨r,b⟩ := w.mem_forward.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨(w.domain r).2,(w.domain r).1,Ne.symm (w.ne r)⟩, (sym _ _).mp b⟩,
        w.asymm r⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have a := card_filter_add_card_filter_not (s:=all) F
  rw [hf,hr] at a
  exact a.symm.trans (by omega)

theorem step_initial {t : Nat} {x y : α} (ht : t < w.L) (e : w.step t x y) : w.R 0 x y := by
  obtain ⟨hx,hy⟩ := w.domain e.1
  refine (w.total 0 hx hy (w.ne e.1)).resolve_right ?_
  intro he
  exact w.asymm e.2 (w.stays_reversed (Nat.zero_le t) (Nat.le_succ t) (by omega) he e.1)

theorem count_pairs (B : α → α → Prop) (P : Nat → Prop)
    (classify : ∀ {t x y}, t < w.L → w.step t x y → (B x y ↔ P (w.rank t y))) :
    (w.forwardPairs B).card = w.count P := by
  let choices := fun p : α × α => ∃ t, t < w.L ∧ w.step t p.1 p.2 ∧ P (w.rank t p.2)
  have found : ∀ p ∈ w.forwardPairs B, choices p := by
    intro p hp
    obtain ⟨a,b⟩ := w.mem_forward.mp hp
    obtain ⟨t, _, ht, e⟩ := w.cross a
    rw [Nat.zero_add] at ht
    exact ⟨t,ht,e,(classify ht e).mp b⟩
  unfold count event score
  rw [span_filter]
  apply card_bij (fun p hp => Classical.choose (found p hp))
  · intro p hp
    obtain ⟨ht,e,h⟩ := Classical.choose_spec (found p hp)
    exact mem_filter.mpr ⟨mem_range.mpr ht, p.1,p.2,e,h⟩
  · intro p hp q hq eq
    have e := (Classical.choose_spec (found p hp)).2.1
    have d := (Classical.choose_spec (found q hq)).2.1
    rw [eq] at e
    exact Prod.ext (w.single e d).1 (w.single e d).2
  · intro t ht
    obtain ⟨tt,x,y,e,h⟩ := mem_filter.mp ht
    have tl := mem_range.mp tt
    have hm : (x,y) ∈ w.forwardPairs B :=
      w.mem_forward.mpr ⟨w.step_initial tl e, (classify tl e).mpr h⟩
    refine ⟨(x,y),hm,?_⟩
    obtain ⟨lt,d,_⟩ := Classical.choose_spec (found (x,y) hm)
    exact w.step_unique (s:=0) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) d e

theorem total_events :
    2*w.count (fun _ => True) = s.card * s.card - s.card := by
  have h := w.double_forward (fun _ _ => True) (by intros; rfl)
  rw [w.count_pairs _ (fun _ => True) (by intros; rfl)] at h
  refine h.symm.trans ((congrArg Finset.card ?_).trans (offDiag_card s))
  exact filter_true_of_mem (by intros; trivial)

end Word
end
end H28
