module

public import H28.Finite.Rank

@[expose] public section

/-! A potential for all suffixes of a group projection.
All arithmetic is over natural numbers with no machine integer bound. -/
set_option autoImplicit false
namespace H28.Finite.Profile
open Bytes Rank

structure Price where
  cold : Nat
  hot : Nat

def Price.atFlag (p : Price) (seen : Bool) := if seen then p.hot else p.cold

def Price.get (p : Price) (seen : Bool) (r : Nat) := Bytes.score (p.atFlag seen) r

def gain (seen : Bool) (h : Hit) : Nat :=
  if h.g = 13 then (if seen then 2 else 1) else 0

def seenAfter (seen : Bool) (h : Hit) : Bool := seen || (h.g == 13)

def checkEdge (k : Nat) (c : Col) (p : Price) (i u : Nat) (seen : Bool) : Bool :=
  let n := fact k
  let t := k-i
  let h := c.event i
  let s := p.atFlag (seenAfter seen h)
  cmp n (Rank.select n t u) (fill n (gain seen h)) (s >>> (8*jump t u)) (p.atFlag seen)

def dense (k : Nat) (c : Col) (p q : Price) : Bool :=
  let n := fact k
  cmp n (fill n 255) 0 q.cold p.cold &&
  cmp n (fill n 255) 0 q.cold p.hot &&
  (List.range k).all fun i =>
    !c.allows i || (List.range (k-i)).all fun u =>
      checkEdge k c p i u false && checkEdge k c p i u true

theorem dense_leave {k c p q} (ok : dense k c p q = true) {r : Nat}
    (hr : r < fact k) (seen : Bool) :
    q.get false r ≤ p.get seen r := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1)
  have ha := get_fill (b:=255) hr (by decide)
  cases seen
  · exact Nat.le_trans (Nat.le_add_right _ _) (cmp_sound h.1 hr ha)
  · exact Nat.le_trans (Nat.le_add_right _ _) (cmp_sound h.2 hr ha)

theorem dense_take {k c p q} (ok : dense k c p q = true)
    {v w i} (h : Asc v i w) (hk : v.length = k)
    (legal : c.allows i = true) (seen : Bool) :
    p.get (seenAfter seen (c.event i)) (rank w) + gain seen (c.event i) ≤
      p.get seen (rank v) := by
  have hi : i < k := hk ▸ h.range.2
  have hr : rank v < fact k := hk ▸ rank_lt v
  obtain ⟨_,hu,hm,hw⟩ := move h hk
  have step := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr hi)
  rw [legal, Bool.not_true,Bool.false_or] at step
  have pair := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp step (gap (k-i) (rank v)) (List.mem_range.mpr hu))
  have e : checkEdge k c p i (gap (k-i) (rank v)) seen = true :=
    match seen with
    | false => pair.1
    | true => pair.2
  have hb : gain seen (c.event i) < 64 := by cases seen <;> unfold gain <;> split <;> decide
  have d := cmp_const_sound e hr hm hb
  rw [score_shr, ← hw] at d
  exact d

end H28.Finite.Profile
