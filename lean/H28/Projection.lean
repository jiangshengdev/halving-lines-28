module

public import H28.Statement
public import H28.Schedule
public import Mathlib.Tactic.Convert

@[expose] public section

/-!
Project by (x,y) ↦ x + t y, retaining y as the other coordinate. The shear
has determinant one. On the finite set there is a parameter t making the
projection injective. Use the slope in these coordinates as primary key.
Equal slopes, including all disjoint simultaneous crossings, are ordered
lexicographically by the projected endpoints. Only three-label orders enter
the proof of adjacency, and those are strict by general position.
-/

namespace H28
open Finset
noncomputable section
open scoped Classical

def absc (t : ℝ) (x : Point) : ℝ := x.1 + t*x.2

private theorem real_above (s : Finset ℝ) : ∃ t : ℝ, ∀ x ∈ s, x < t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun x hx => (notMem_empty x hx).elim⟩
  | @insert a s ha ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max (a+1) b, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    · exact lt_of_lt_of_le (hb x h) (le_max_right _ _)

structure Shear (s : Finset Point) where
  t : ℝ
  inj : Set.InjOn (absc t) ↑s

theorem shear_exists (s : Finset Point) : Nonempty (Shear s) := by
  let bad := fun p : Point × Point => (p.2.1-p.1.1)/(p.1.2-p.2.2)
  obtain ⟨t,ht⟩ := real_above ((s ×ˢ s).image bad)
  refine ⟨⟨t, ?_⟩⟩
  intro a ha b hb he
  by_cases v : a.2 = b.2
  · unfold absc at he
    rw [v] at he
    exact Prod.ext (add_right_cancel he) v
  · have h : bad (a,b) < t := ht _ (mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩,rfl⟩)
    have e : bad (a,b) = t := by
      apply (div_eq_iff (sub_ne_zero.mpr v)).mpr
      calc
        b.1-a.1 = (absc t b - absc t a) + t*(a.2-b.2) := by unfold absc; ring
        _ = t*(a.2-b.2) := by rw [he, sub_self, zero_add]
    exact (ne_of_lt h e).elim

namespace Shear
variable {s : Finset Point} (f : Shear s)

abbrev X := absc f.t

def Base (a b : Point) := a ∈ s ∧ b ∈ s ∧ f.X a < f.X b

def slope (a b : Point) := (b.2-a.2)/(f.X b-f.X a)

def Before (a b c d : Point) : Prop :=
  f.slope a b < f.slope c d ∨ (f.slope a b = f.slope c d ∧
    (f.X a < f.X c ∨ (f.X a = f.X c ∧ f.X b < f.X d)))

def time (a b : Point) : Nat := ((s ×ˢ s).filter fun q => f.Before q.1 q.2 a b).card

variable {a b c d u v : Point}

theorem total (ha : a ∈ s) (hb : b ∈ s) (h : a ≠ b) : f.Base a b ∨ f.Base b a := by
  have hn : f.X a ≠ f.X b := fun he => h (f.inj ha hb he)
  exact (lt_or_gt_of_ne hn).imp (fun h' => ⟨ha, hb, h'⟩) (fun h' => ⟨hb, ha, h'⟩)

theorem base_ne (h : f.Base a b) : a ≠ b :=
  fun e => ne_of_lt h.2.2 (congrArg f.X e)

theorem base_trans (h : f.Base a b) (k : f.Base b c) : f.Base a c :=
  ⟨h.1, k.2.1, h.2.2.trans k.2.2⟩

theorem before_trans (h : f.Before a b c d) (k : f.Before c d u v) :
    f.Before a b u v := by
  rcases h with h|⟨h,h'⟩ <;> rcases k with k|⟨k,k'⟩
  · exact Or.inl (h.trans k)
  · exact Or.inl (h.trans_eq k)
  · exact Or.inl (h.trans_lt k)
  · refine Or.inr ⟨h.trans k, ?_⟩
    rcases h' with h'|⟨h',h''⟩ <;> rcases k' with k'|⟨k',k''⟩
    · exact Or.inl (h'.trans k')
    · exact Or.inl (h'.trans_eq k')
    · exact Or.inl (h'.trans_lt k')
    · exact Or.inr ⟨h'.trans k', h''.trans k''⟩

theorem time_lt (ab : f.Base a b) (h : f.Before a b c d) :
    f.time a b < f.time c d := by
  apply card_lt_card
  constructor
  · intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1, f.before_trans (mem_filter.mp hq).2 h⟩
  · intro sub
    have g : (a,b) ∈ (s ×ˢ s).filter (fun q => f.Before q.1 q.2 c d) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨ab.1,ab.2.1⟩,h⟩
    have bad : f.Before a b a b := (mem_filter.mp (sub g)).2
    simp [Before] at bad

theorem slope_lt (ab : f.Base a b) (h : f.slope a b < f.slope c d) :
    f.time a b < f.time c d := f.time_lt ab (.inl h)

theorem time_inj (ab : f.Base a b) (cd : f.Base c d)
    (e : f.time a b = f.time c d) : a = c ∧ b = d := by
  have ac : ¬f.Before a b c d := fun h => ne_of_lt (f.time_lt ab h) e
  have ca : ¬f.Before c d a b := fun h => ne_of_lt (f.time_lt cd h) e.symm
  have h : f.slope a b = f.slope c d :=
    le_antisymm (not_lt.mp (fun h => ca (.inl h))) (not_lt.mp (fun h => ac (.inl h)))
  have u : f.X a = f.X c :=
    le_antisymm (not_lt.mp (fun g => ca (.inr ⟨h.symm,.inl g⟩)))
      (not_lt.mp (fun g => ac (.inr ⟨h,.inl g⟩)))
  have v : f.X b = f.X d :=
    le_antisymm (not_lt.mp (fun g => ca (.inr ⟨h.symm,.inr ⟨u.symm,g⟩⟩)))
      (not_lt.mp (fun g => ac (.inr ⟨h,.inr ⟨u,g⟩⟩)))
  exact ⟨f.inj ab.1 cd.1 u, f.inj ab.2.1 cd.2.1 v⟩

/-- Slope comparisons after clearing two strictly positive denominators. -/
theorem cmp (ab : f.Base a b) (cd : f.Base c d) :
    f.slope a b < f.slope c d ↔
    0 < (d.2-c.2)*(f.X b-f.X a) - (b.2-a.2)*(f.X d-f.X c) := by
  unfold slope
  rw [div_lt_div_iff₀ (sub_pos.mpr ab.2.2) (sub_pos.mpr cd.2.2), sub_pos]

theorem forward (ab : f.Base a b) (bc : f.Base b c) (h : 0 < det a b c) :
    f.time a b < f.time a c ∧ f.time a c < f.time b c := by
  have ac := f.base_trans ab bc
  constructor
  · apply f.slope_lt ab
    rw [f.cmp ab ac]
    convert h using 1
    unfold X absc det
    ring
  · apply f.slope_lt ac
    rw [f.cmp ac bc]
    convert h using 1
    unfold X absc det
    ring

theorem backward (ab : f.Base a b) (bc : f.Base b c) (h : det a b c < 0) :
    f.time b c < f.time a c ∧ f.time a c < f.time a b := by
  have ac := f.base_trans ab bc
  have h' := neg_pos.mpr h
  constructor
  · apply f.slope_lt bc
    rw [f.cmp bc ac]
    convert h' using 1
    unfold X absc det
    ring
  · apply f.slope_lt ac
    rw [f.cmp ac ab]
    convert h' using 1
    unfold X absc det
    ring

def schedule (gp : GeneralPosition s) : Schedule (fun x => x ∈ s) where
  base := f.Base
  domain h := ⟨h.1,h.2.1⟩
  asymm h k := lt_asymm h.2.2 k.2.2
  trans := f.base_trans
  total := f.total
  L := (s ×ˢ s).card + 1
  length := Nat.succ_pos _
  time := f.time
  valid _ := Nat.lt_succ_of_le (card_filter_le _ _)
  inj := f.time_inj
  between {x y z} h k := by
    have nz := gp x h.1 y k.1 z k.2.1 (f.base_ne h) (f.base_ne (f.base_trans h k)) (f.base_ne k)
    exact (lt_or_gt_of_ne nz).elim (fun q => .inr (f.backward h k q))
      (fun q => .inl (f.forward h k q))

/-- For an oriented meeting with a first and b second, the labels before a
are exactly the negative open half-plane. This holds also when unrelated
pairs have identical slopes. -/
theorem earlier_iff (gp : GeneralPosition s) (ab : f.Base a b) (hc : c ∈ s) :
    (f.schedule gp).word.R (f.time a b) c a ↔ det a b c < 0 := by
  let D := f.schedule gp
  have hab : D.base a b := ab
  have ev : D.word.step (f.time a b) a b := D.event hab
  by_cases ca : c = a
  · subst c
    exact ⟨fun h => (D.word.ne h rfl).elim,
      fun h => (ne_of_lt h (det_self_left _ _)).elim⟩
  by_cases cb : c = b
  · subst c
    exact ⟨fun h => (D.word.asymm ev.1 h).elim,
      fun h => (ne_of_lt h (det_self_right _ _)).elim⟩
  have nz := gp a ab.1 b ab.2.1 c hc (f.base_ne ab) (Ne.symm ca) (Ne.symm cb)
  change D.R (D.time a b) c a ↔ _
  rw [D.first_half (Nat.le_of_lt (D.valid hab))]
  rcases f.total hc ab.1 ca with hca|hac
  · rw [D.fwd (show D.base c a from hca)]
    change f.time a b ≤ f.time c a ↔ _
    have cycle : det c a b = det a b c := by unfold det; ring
    rcases lt_or_gt_of_ne nz with h|h
    · have u := f.backward hca ab (cycle.trans_lt h)
      exact iff_of_true (u.1.trans u.2).le h
    · have u := f.forward hca ab (h.trans_eq cycle.symm)
      exact iff_of_false (not_le_of_gt (u.1.trans u.2)) (not_lt_of_ge h.le)
  · rw [D.rev (show D.base a c from hac)]
    change f.time a c < f.time a b ↔ _
    rcases lt_or_gt_of_ne nz with h|h
    · refine iff_of_true (f.slope_lt hac ?_) h
      rw [f.cmp hac ab]
      convert neg_pos.mpr h using 1
      unfold X absc det
      ring
    · refine iff_of_false (not_lt_of_ge (le_of_lt (f.slope_lt ab ?_))) (not_lt_of_ge h.le)
      rw [f.cmp ab hac]
      have hp : 0 < det a b c := h
      convert hp using 1
      unfold X absc det
      ring

end Shear
end
end H28
