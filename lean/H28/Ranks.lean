module

public import H28.Word
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

@[expose] public section

/-! Zero-based positions of a finite word. -/
namespace H28
open Finset
noncomputable section
open scoped Classical

abbrev Sweep {α : Type} (s : Finset α) := Word (fun x => x ∈ s)

namespace Word
variable {α : Type} {s : Finset α} (w : Sweep s)
variable {x y z : α} {t u : Nat}

def below (t : Nat) (x : α) : Finset α := s.filter (fun y => w.R t y x)
def rank (t : Nat) (x : α) : Nat := (w.below t x).card

@[simp] theorem mem_below : y ∈ w.below t x ↔ w.R t y x := by
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(w.domain h).1, h⟩⟩

@[simp] theorem self_not_mem (t : Nat) (x : α) : x ∉ w.below t x :=
  fun h => w.ne (w.mem_below.mp h) rfl

theorem rank_lt_card (t : Nat) (hx : x ∈ s) : w.rank t x < s.card := by
  exact card_lt_card ⟨filter_subset _ s, fun h => w.self_not_mem t x (h hx)⟩

theorem rank_lt (h : w.R t x y) : w.rank t x < w.rank t y := by
  apply card_lt_card
  constructor
  · intro z hz
    exact w.mem_below.mpr (w.trans (w.mem_below.mp hz) h)
  · exact fun k => w.self_not_mem t x (k (w.mem_below.mpr h))

theorem rank_compare (hx : x ∈ s) (hy : y ∈ s) :
    w.rank t x < w.rank t y ↔ w.R t x y := by
  refine ⟨fun h => ?_, w.rank_lt⟩
  have hne : x ≠ y := fun e => (Nat.ne_of_lt h) (congrArg (w.rank t) e)
  exact (w.total t hx hy hne).resolve_right fun k => Nat.lt_asymm h (w.rank_lt k)

theorem rank_inj (t : Nat) : Set.InjOn (w.rank t) ↑s := by
  intro x hx y hy same
  apply Classical.byContradiction
  intro ne
  rcases w.total t hx hy ne with h|h
  · exact Nat.ne_of_lt (w.rank_lt h) same
  · exact Nat.ne_of_lt (w.rank_lt h) same.symm

theorem all_ranks (t : Nat) :
    s.image (w.rank t) = range s.card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (w.rank_lt_card t hx)
  · rw [card_range, card_image_of_injOn (w.rank_inj t)]

theorem has_rank (t : Nat) {i : Nat} (h : i < s.card) :
    ∃ x ∈ s, w.rank t x = i := by
  have hh := mem_range.mpr h
  rw [← w.all_ranks t] at hh
  exact mem_image.mp hh

theorem prefix_card (t k : Nat) (hk : k ≤ s.card) :
    (s.filter (fun x => w.rank t x < k)).card = k := by
  let P := s.filter (fun x => w.rank t x < k)
  have eq : P.image (w.rank t) = range k := by
    ext i
    constructor
    · intro hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (mem_filter.mp hx).2
    · intro hi
      have hi' := mem_range.mp hi
      obtain ⟨x, hx, ex⟩ := w.has_rank t (Nat.lt_of_lt_of_le hi' hk)
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ex ▸ hi'⟩, ex⟩
  have inj : Set.InjOn (w.rank t) ↑P := fun _ h _ k =>
    w.rank_inj t (mem_filter.mp h).1 (mem_filter.mp k).1
  exact (card_image_of_injOn inj).symm.trans ((congrArg Finset.card eq).trans (card_range _))

theorem rank_mirror (hx : x ∈ s) (t : Nat) :
    w.rank t x + w.rank (t+w.L) x + 1 = s.card := by
  let p := fun y => w.R t y x
  have neg : s.filter (fun y => ¬p y) = insert x (w.below (t+w.L) x) := by
    ext y
    rw [mem_filter, mem_insert, w.mem_below, w.antipode]
    by_cases he : y = x
    · subst y
      exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hx, fun h => w.ne h rfl⟩⟩
    constructor
    · rintro ⟨hy, hn⟩
      exact Or.inr ((w.flip hy hx he).mp hn)
    · rintro (e|h)
      · exact (he e).elim
      · exact ⟨(w.domain h).2, w.asymm h⟩
  have h := card_filter_add_card_filter_not (s:=s) p
  rw [neg, card_insert_of_notMem (w.self_not_mem _ _)] at h
  exact (Nat.add_assoc _ _ _).trans h

theorem exchange {x y : α} {t : Nat} (h : w.step t x y) :
    w.rank t y = w.rank t x + 1 ∧
    w.rank (t+1) x = w.rank t x + 1 ∧ w.rank (t+1) y = w.rank t x := by
  have xy := w.ne h.1
  have e : w.below t y = insert x (w.below t x) := by
    ext z
    rw [mem_insert, w.mem_below, w.mem_below]
    by_cases a : z = x
    · subst z; exact ⟨fun _ => Or.inl rfl, fun _ => h.1⟩
    by_cases b : z = y
    · subst z
      exact ⟨fun k => (w.ne k rfl).elim, fun k => k.elim (fun p => (a p).elim)
        (fun p => (w.asymm h.1 p).elim)⟩
    exact ⟨fun g => Or.inr ((w.adjacent h a b).mpr g),
      fun g => (w.adjacent h a b).mp (g.resolve_left a)⟩
  have k : w.below (t+1) y = w.below t x := by
    ext z
    rw [w.mem_below, w.mem_below]
    by_cases a : z = x
    · subst z
      exact ⟨fun g => (w.asymm h.2 g).elim, fun g => (w.ne g rfl).elim⟩
    by_cases b : z = y
    · subst z
      exact ⟨fun g => (w.ne g rfl).elim, fun g => (w.asymm h.1 g).elim⟩
    exact ((w.others h a b y).symm.trans (w.adjacent h a b).symm)
  have f : w.below (t+1) x = insert y (w.below t x) := by
    ext z
    rw [mem_insert, w.mem_below, w.mem_below]
    by_cases a : z = x
    · subst z
      exact ⟨fun g => (w.ne g rfl).elim, fun g => g.elim (fun p => (xy p).elim)
        (fun p => (w.ne p rfl).elim)⟩
    by_cases b : z = y
    · subst z; exact ⟨fun _ => Or.inl rfl, fun _ => h.2⟩
    exact ⟨fun g => Or.inr ((w.others h a b x).mpr g),
      fun g => (w.others h a b x).mp (g.resolve_left b)⟩
  have ynot : y ∉ w.below t x := fun hy => w.asymm h.1 (w.mem_below.mp hy)
  unfold rank
  rw [e, f, k, card_insert_of_notMem ynot, card_insert_of_notMem (w.self_not_mem _ _)]
  exact ⟨rfl, rfl, rfl⟩

theorem unchanged (h : w.step t x y) (zx : z ≠ x) (zy : z ≠ y) :
    w.rank (t+1) z = w.rank t z := by
  unfold rank
  congr 1
  ext a
  rw [w.mem_below, w.mem_below]
  exact (w.stable h (fun k => zy k.2.symm) (fun k => zx k.1.symm)).symm

theorem rising_step (hx : x ∈ s) (t : Nat) (h : w.rank t x < w.rank (t+1) x) :
    ∃ y, w.step t x y := by
  by_contra! nh
  apply Nat.not_le_of_lt h
  apply card_le_card
  intro y hy
  have k := w.mem_below.mp hy
  obtain g | g := w.total t (w.domain k).1 hx (w.ne k)
  · exact w.mem_below.mpr g
  · exact (nh y ⟨g,k⟩).elim

theorem falling_step (hx : x ∈ s) (t : Nat) (h : w.rank (t+1) x < w.rank t x) :
    ∃ y, w.step t y x := by
  by_contra! nh
  apply Nat.not_le_of_lt h
  apply card_le_card
  intro y hy
  have k := w.mem_below.mp hy
  obtain g | g := w.total (t+1) (w.domain k).1 hx (w.ne k)
  · exact w.mem_below.mpr g
  · exact (nh y ⟨k,g⟩).elim

theorem speed (hx : x ∈ s) (t : Nat) : w.rank (t+1) x ≤ w.rank t x + 1 := by
  by_cases h : w.rank t x < w.rank (t+1) x
  · obtain ⟨y, k⟩ := w.rising_step hx t h
    exact (w.exchange k).2.1.le
  · omega

theorem sweep {b : Nat} (hx : x ∈ s) (first : w.rank b x = 0)
    (bt : b ≤ t) (tu : t ≤ u) (ub : u ≤ b+w.L) :
    w.rank t x ≤ w.rank u x := by
  apply card_le_card
  intro y hy
  have k := w.mem_below.mp hy
  have early : w.R b x y := by
    refine (w.total b hx (w.domain k).1 (Ne.symm (w.ne k))).resolve_right ?_
    intro he
    have := w.rank_lt he
    omega
  exact w.mem_below.mpr (w.stays_reversed bt tu ub early k)

def motion (size : 5 ≤ s.card) : Motion α where
  N := s.card
  L := w.L
  active x := x ∈ s
  pos := w.rank
  size := size
  length := w.length
  first t := w.has_rank t (by omega)
  mirror _ hx := w.rank_mirror hx
  speed _ hx := w.speed hx
  sweep _ hx _ h _ _ := w.sweep hx h

end Word
end
end H28
