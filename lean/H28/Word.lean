module

public import H28.Marks

@[expose] public section

/-! An order changes by at most one inversion in each tick. Keeping silent ticks
when restricting to a subset avoids any need to renumber times after deletion. -/
namespace H28

def Switch {α : Type} (R : Nat → α → α → Prop) (t : Nat) (x y : α) : Prop :=
  R t x y ∧ R (t+1) y x

structure Word {α : Type} (A : α → Prop) where
  L : Nat
  length : 0 < L
  R : Nat → α → α → Prop
  domain : ∀ {t x y}, R t x y → A x ∧ A y
  asymm : ∀ {t x y}, R t x y → ¬ R t y x
  trans : ∀ {t x y z}, R t x y → R t y z → R t x z
  total : ∀ (t : Nat) {x y}, A x → A y → x ≠ y → R t x y ∨ R t y x
  antipode : ∀ t x y, R (t+L) x y ↔ R t y x
  single : ∀ {t x y z p}, Switch R t x y → Switch R t z p → x = z ∧ y = p
  reduced : ∀ {t u x y}, t < u → u < t+L → Switch R t x y → ¬ Switch R u y x

namespace Word
variable {α : Type} {A : α → Prop} (w : Word A)

abbrev step := Switch w.R

theorem ne {t : Nat} {x y : α} (h : w.R t x y) : x ≠ y := by
  rintro rfl
  exact w.asymm h h

theorem flip {t : Nat} {x y : α} (hx : A x) (hy : A y) (hne : x ≠ y) :
    ¬ w.R t x y ↔ w.R t y x :=
  ⟨fun h => (w.total t hx hy hne).resolve_left h, fun h => w.asymm h⟩

theorem periodic (t : Nat) (x y : α) : w.R (t+w.L+w.L) x y ↔ w.R t x y := by
  rw [w.antipode, w.antipode]

theorem step_mirror (t : Nat) (x y : α) : w.step (t+w.L) x y ↔ w.step t y x := by
  unfold step Switch
  rw [show t+w.L+1 = t+1+w.L by omega, w.antipode, w.antipode]

theorem change {t u : Nat} {x y : α} (le : t ≤ u)
    (start : w.R t x y) (finish : w.R u y x) :
    ∃ v, t ≤ v ∧ v < u ∧ w.step v x y := by
  obtain ⟨n, ⟨ge, endRel⟩, first⟩ :=
    firstHit (fun i => t ≤ i ∧ w.R i y x) ⟨u, le, finish⟩
  have lt : t < n := by
    apply Nat.lt_of_not_ge
    intro h
    have he : n = t := by omega
    rw [he] at endRel
    exact w.asymm start endRel
  have hi := first u ⟨le, finish⟩
  obtain _ | v := n
  · omega
  refine ⟨v, by omega, by omega, ?_, endRel⟩
  refine (w.total v (w.domain start).1 (w.domain start).2 (w.ne start)).resolve_right ?_
  intro h
  have := first v ⟨by omega, h⟩
  omega

theorem cross {s : Nat} {x y : α} (h : w.R s x y) :
    ∃ v, s ≤ v ∧ v < s+w.L ∧ w.step v x y :=
  w.change (Nat.le_add_right s w.L) h ((w.antipode s y x).mpr h)

theorem stays_reversed {s t u : Nat} {x y : α}
    (st : s ≤ t) (tu : t ≤ u) (us : u ≤ s+w.L)
    (h : w.R s x y) (k : w.R t y x) : w.R u y x := by
  refine (w.total u (w.domain k).1 (w.domain k).2 (w.ne k)).resolve_right ?_
  intro he
  obtain ⟨a, ha, ah, ea⟩ := w.change st h k
  obtain ⟨b, hb, bh, eb⟩ := w.change tu k he
  exact w.reduced (by omega) (by omega) ea eb

theorem step_unique {s t u : Nat} {x y : α}
    (st : s ≤ t) (ts : t < s+w.L) (su : s ≤ u) (us : u < s+w.L)
    (h : w.step t x y) (k : w.step u x y) : t = u := by
  by_cases htu : t < u
  · have p := w.stays_reversed (s:=t) (t:=t+1) (u:=u) (by omega) (by omega)
      (by omega) h.1 h.2
    exact False.elim (w.asymm k.1 p)
  by_cases hut : u < t
  · have p := w.stays_reversed (s:=u) (t:=u+1) (u:=t) (by omega) (by omega)
      (by omega) k.1 k.2
    exact False.elim (w.asymm h.1 p)
  omega

theorem stable {t : Nat} {x y u v : α} (h : w.step t x y)
    (diff : ¬ (x = u ∧ y = v)) (rev : ¬ (x = v ∧ y = u)) :
    w.R t u v ↔ w.R (t+1) u v := by
  constructor
  · intro k
    refine (w.total (t+1) (w.domain k).1 (w.domain k).2 (w.ne k)).resolve_right ?_
    exact fun hh => diff (w.single h ⟨k, hh⟩)
  · intro k
    refine (w.total t (w.domain k).1 (w.domain k).2 (w.ne k)).resolve_right ?_
    exact fun hh => rev (w.single h ⟨hh, k⟩)

theorem others {t : Nat} {x y z : α} (h : w.step t x y) (hx : z ≠ x) (hy : z ≠ y)
    (u : α) : w.R t z u ↔ w.R (t+1) z u :=
  w.stable h (fun k => hx k.1.symm) (fun k => hy k.2.symm)

theorem adjacent {t : Nat} {x y z : α} (h : w.step t x y) (hx : z ≠ x) (hy : z ≠ y) :
    w.R t z x ↔ w.R t z y := by
  refine ⟨fun hz => w.trans hz h.1, ?_⟩
  intro hz
  exact (w.others h hx hy x).mpr (w.trans ((w.others h hx hy y).mp hz) h.2)

theorem no_between {t : Nat} {x y z : α} (h : w.step t x y)
    (hx : w.R t x z) (hy : w.R t z y) : False :=
  w.asymm hx ((w.adjacent h (Ne.symm (w.ne hx)) (w.ne hy)).mpr hy)

def restrict (B : α → Prop) (sub : ∀ {x}, B x → A x) : Word B where
  L := w.L
  length := w.length
  R t x y := B x ∧ B y ∧ w.R t x y
  domain h := ⟨h.1, h.2.1⟩
  asymm h k := w.asymm h.2.2 k.2.2
  trans h k := ⟨h.1, k.2.1, w.trans h.2.2 k.2.2⟩
  total t _ _ hx hy ne := (w.total t (sub hx) (sub hy) ne).imp
    (fun h => ⟨hx,hy,h⟩) (fun h => ⟨hy,hx,h⟩)
  antipode t x y := ⟨fun h => ⟨h.2.1, h.1, (w.antipode t x y).mp h.2.2⟩,
    fun h => ⟨h.2.1, h.1, (w.antipode t x y).mpr h.2.2⟩⟩
  single h k := w.single ⟨h.1.2.2, h.2.2.2⟩ ⟨k.1.2.2, k.2.2.2⟩
  reduced h k l m := w.reduced h k ⟨l.1.2.2, l.2.2.2⟩ ⟨m.1.2.2, m.2.2.2⟩

theorem restrict_step {B : α → Prop} (sub : ∀ {x}, B x → A x) (t : Nat) (x y : α) :
    (w.restrict B sub).step t x y ↔ B x ∧ B y ∧ w.step t x y := by
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.2.2⟩,
    fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.1, h.1, h.2.2.2⟩⟩

end Word
end H28
