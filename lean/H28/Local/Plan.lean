module

public import H28.Local.Sort

@[expose] public section

/-!
A prefix state consists of never-departed initial residents I, still listed in
the original order, and the occupants E who have entered since the start.
Erasing a departing label from *both* lists and appending the entrant to E
handles re-entry, even if a pair resides together on many separate occasions.

For a pair whose younger member belongs to E, the older was on the left
when that member entered. If the real row now has them in reverse order,
their exchange has already occurred and its direction is certified by R.
This one invariant suffices to pay for both bubbling and final sorting.
-/
namespace H28.Local
open List
variable {α : Type} {R : α → α → Prop}
  {p q I E : List α} {x y : α}

@[simp] theorem Pre.singleton {z : α} : ¬ Pre [z] x y := by simp [Pre.cons]

theorem Pre.snoc : Pre (p ++ [y]) x y ↔ x ∈ p := by
  rw [Pre.append]
  exact ⟨fun h => h.elim Pre.left (fun k => (k.resolve_left Pre.singleton).1),
    fun h => .inr (.inr ⟨h,mem_cons_self⟩)⟩

theorem Pre.end_iff {z : α} : Pre (p ++ [z]) x y ↔ Pre p x y ∨ x ∈ p ∧ y = z := by
  simp [Pre.append]

noncomputable section
open scoped Classical

/-- Permanent residents in the order supplied by the original prefix. -/
def fixed (I : List α) : List α → List α
  | [] => I
  | z :: xs => fixed (I.erase z) xs

/-- Permanent residents followed by initial residents in reverse order
of first departure. A repeated departure cannot insert a second copy. -/
def plan (I : List α) : List α → List α
  | [] => I
  | z :: xs => plan (I.erase z) xs ++ if z ∈ I then [z] else []

theorem plan_perm (I xs : List α) : plan I xs ~ I := by
  induction xs generalizing I with
  | nil => exact .refl _
  | cons z xs ih =>
    rw [plan]
    split
    next h =>
      exact ((ih _).append_right _).trans ((perm_append_singleton _ _).trans
        (perm_cons_erase h).symm)
    next h => simpa [erase_of_not_mem h] using ih I

theorem fixed_sublist (I xs : List α) : fixed I xs <+ I := by
  induction xs generalizing I with
  | nil => exact .refl _
  | cons z xs ih => exact (ih _).trans erase_sublist

theorem mem_fixed {xs : List α} (n : I.Nodup) : x ∈ fixed I xs ↔ x ∈ I ∧ x ∉ xs := by
  induction xs generalizing I with
  | nil => simp [fixed]
  | cons z xs ih =>
    rw [fixed,ih (n.sublist erase_sublist),n.mem_erase_iff,mem_cons,not_or]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨b,a,c⟩,fun ⟨a,b,c⟩ => ⟨⟨b,a⟩,c⟩⟩

theorem fixed_plan (I xs : List α) : fixed I xs <+: plan I xs := by
  induction xs generalizing I with
  | nil => exact ⟨[],by simp [fixed,plan]⟩
  | cons z xs ih =>
    rw [fixed,plan]
    exact (ih _).trans (prefix_append _ _)

structure State (R : α → α → Prop) (p I E : List α) : Prop where
  nd : p.Nodup
  rows : p ~ I ++ E
  initial : ∀ {a b}, Pre I a b → R a b
  joint : ∀ {a b}, (a ∈ I ∧ b ∈ E ∨ Pre E a b) → Pre p b a → R a b

namespace State

theorem start (n : p.Nodup) (o : ∀ {a b}, Pre p a b → R a b) :
    State R p p [] := by
  exact ⟨n,by simp,o,by simp⟩

theorem parts (h : State R p I E) : I.Nodup ∧ E.Nodup ∧ ∀ x ∈ I, x ∉ E :=
  nodup_parts (h.rows.nodup_iff.mp h.nd)

theorem inside (h : State R p I E) {e : Move α} (src : e.src = p) (o : R e.x e.y) :
    State R e.dst I E := by
  subst p
  refine ⟨e.perm.nodup_iff.mp h.nd,e.perm.symm.trans h.rows,h.initial,?_⟩
  intro a b j r
  by_cases d : b = e.y ∧ a = e.x
  · rw [d.1,d.2]
    exact o
  exact h.joint j (e.prior r d)

theorem final (h : State R p I E) {a b : α} (k : Pre (I ++ E) a b) (r : Pre p b a) :
    R a b := by
  rcases Pre.append.mp k with f|f|f
  · exact h.initial f
  · exact h.joint (.inr f) r
  · exact h.joint (.inl f) r

theorem erase_both (h : State R (p ++ [x]) I E) :
    p ~ I.erase x ++ E.erase x := by
  have hx : x ∉ p := fun k => (nodup_parts h.nd).2.2 x k mem_cons_self
  have r := h.rows.erase x
  rw [erase_append_right _ hx,erase_cons_head,append_nil] at r
  by_cases a : x ∈ I
  · rw [erase_append_left E a] at r
    rwa [erase_of_not_mem (h.parts.2.2 _ a)]
  · rw [erase_append_right E a] at r
    rwa [erase_of_not_mem a]

theorem cross (h : State R (p ++ [x]) I E) (n : (p ++ [y]).Nodup) :
    State R (p ++ [y]) (I.erase x) (E.erase x ++ [y]) := by
  have ny : y ∉ p := fun k => (nodup_parts n).2.2 _ k mem_cons_self
  refine ⟨n,by rw [← append_assoc]; exact h.erase_both.append_right _,
    fun b => h.initial (b.mono erase_sublist),?_⟩
  intro a b j r
  have ha : a ∈ p := by
    apply h.erase_both.mem_iff.mpr
    rcases j with h'|h'
    · exact mem_append_left _ h'.1
    · exact mem_append_right _ ((Pre.end_iff.mp h').elim Pre.left And.left)
  have an : a ≠ y := fun e => ny (e ▸ ha)
  have r' : Pre p b a := (Pre.end_iff.mp r).resolve_right fun k => an k.2
  have bn : b ≠ y := fun e => ny (e ▸ r'.left)
  refine h.joint ?_ (r'.mono (sublist_append_left _ _))
  rcases j with ⟨a',b'⟩|j
  · have b'' : b ∈ E.erase x :=
      (mem_append.mp b').resolve_right fun k => bn (mem_singleton.mp k)
    exact .inl ⟨erase_sublist.subset a',erase_sublist.subset b''⟩
  · exact .inr (((Pre.end_iff.mp j).resolve_right fun k => bn k.2).mono erase_sublist)

/-- The exiting label can be moved to the right edge by crossing just B.
The labels it crosses have entered the prefix and each crossing is legal.
A contains the full permanent prefix, including when the exit is a re-exit. -/
theorem prepare (h : State R (p ++ [x]) I E) (xs : List α) :
    ∃ A B,
      plan I (x :: xs) ++ E = A ++ x :: B ∧
      plan (I.erase x) xs ++ E.erase x = A ++ B ∧
      fixed I (x :: xs) <+: A ∧
      ∀ z ∈ B, z ∈ E ∧ R x z := by
  have before (z : α) (hz : z ∈ E.erase x) : Pre (p ++ [x]) z x :=
    Pre.snoc.mpr (h.erase_both.mem_iff.mpr (mem_append_right _ hz))
  rw [plan,fixed]
  by_cases hx : x ∈ I
  · have e := erase_of_not_mem (h.parts.2.2 x hx)
    refine ⟨_,E,by rw [if_pos hx,append_assoc,singleton_append],by rw [e],
      fixed_plan _ _,?_⟩
    exact fun z hz => ⟨hz,h.joint (.inl ⟨hx,hz⟩) (before z (by rwa [e]))⟩
  · have ne := h.parts.2.1
    have xe : x ∈ E := (mem_append.mp (h.rows.mem_iff.mp
      (mem_append_right _ mem_cons_self))).resolve_left hx
    obtain ⟨C,B,rfl⟩ := append_of_mem xe
    have xc : x ∉ C := fun k => (nodup_parts ne).2.2 _ k mem_cons_self
    refine ⟨plan (I.erase x) xs ++ C,B,?_,?_,
      (fixed_plan _ _).trans (prefix_append _ _),?_⟩
    · simp [hx]
    · rw [erase_append_right _ xc,erase_cons_head,append_assoc]
    intro z hz
    have older : Pre (C ++ x :: B) x z :=
      Pre.append.mpr (.inr (.inl (Pre.cons.mpr (.inr ⟨rfl,hz⟩))))
    exact ⟨older.right, h.joint (.inr older) (before z (by
      rw [erase_append_right _ xc,erase_cons_head]; exact mem_append_right _ hz))⟩

end State
end
end H28.Local
