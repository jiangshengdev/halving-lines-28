module

public import Std

@[expose] public section

/-!
Arithmetic for the deletion argument.  Gate r exchanges zero-based positions r-1 and r.
`front` is the number of deleted labels preceding the two meeting labels.  Thus an
inner gate r is lifted to r+front, and there are three extra labels in total.
-/
namespace H28.Budget

def layer (N r : Nat) := min (r-1) (N-r-1)

theorem mirror {N r : Nat} (hr : 1 ≤ r) (hN : r < N) :
    layer N (N-r) = layer N r := by
  unfold layer
  omega

theorem shallow_iff {N k r : Nat} :
    layer N r ≤ k ↔ r ≤ k+1 ∨ N ≤ r+k+1 := by
  unfold layer
  omega

theorem separate {n k : Nat} (small : 2*k+4 ≤ n) (positive : 1 ≤ k) :
    2*k ≤ n-3 ∧ (2 ≤ k → k-2 < layer (n-3) k) := by
  unfold layer
  omega

/-- Each polarity is an inequality, so that neither side ever relies on
assigning the odd middle slot by its numerical position alone. -/
def behind (p z : Nat) : Nat := if p < z then 1 else 0

def zone (n p q v : Nat) : Prop :=
  (p + n/2 < n ∧ n/2 ≤ q ∧ n/2 ≤ v) ∨
  (n/2 ≤ p ∧ q + n/2 < n ∧ n/2 ≤ v) ∨
  (n/2 ≤ p ∧ n/2 ≤ q ∧ v + n/2 < n)

/-- g-1 and g are the two occupied positions of a surviving pair after the
transition. The three poles have distinct positions, all outside those two. -/
structure Lift (n i g : Nat) : Prop where
  core : 1 ≤ i
  fits : i < n-3
  up : i ≤ g
  extra : g ≤ i+3
  front : g-i ≤ 1+(g-1-n/2)
  back : n-g-1 ≤ n/2 → 1 ≤ g-i


private theorem count_front {p q v m z : Nat} (hq : m ≤ q) (hv : m ≤ v) (diff : q ≠ v) :
    behind p z + behind q z + behind v z ≤ 1+(z-m) := by
  have a : behind p z ≤ 1 := by unfold behind; split <;> omega
  have b : behind q z + behind v z ≤ z-m := by
    unfold behind
    split <;> split <;> omega
  omega

private theorem count_back {n p g : Nat} (hp : p+n/2 < n) (pos : 1 ≤ g)
    (free : p ≠ g-1 ∧ p ≠ g) (right : n-g-1 ≤ n/2) :
    1 ≤ behind p (g-1) := by
  unfold behind
  split <;> omega

theorem lift_of_zone {n p q v i g : Nat} (side : zone n p q v)
    (idx : 1 ≤ i) (fits : i < n-3)
    (pair : g = i + behind p (g-1) + behind q (g-1) + behind v (g-1))
    (diff : p ≠ q ∧ p ≠ v ∧ q ≠ v)
    (free : (p ≠ g-1 ∧ p ≠ g) ∧ (q ≠ g-1 ∧ q ≠ g) ∧ (v ≠ g-1 ∧ v ≠ g)) :
    Lift n i g := by
  have one (x : Nat) : behind x (g-1) ≤ 1 := by unfold behind; split <;> omega
  have hp := one p
  have hq := one q
  have hv := one v
  refine ⟨idx, fits, by omega, by omega, ?_, ?_⟩
  · rcases side with ⟨_,b,c⟩|⟨a,_,c⟩|⟨a,b,_⟩
    · have := count_front (p:=p) (z:=g-1) b c diff.2.2; omega
    · have := count_front (p:=q) (z:=g-1) a c diff.2.1; omega
    · have := count_front (p:=v) (z:=g-1) a b diff.1; omega
  · intro right
    rcases side with ⟨a,_,_⟩|⟨_,b,_⟩|⟨_,_,c⟩
    · have := count_back a (by omega) free.1 right; omega
    · have := count_back b (by omega) free.2.1 right; omega
    · have := count_back c (by omega) free.2.2 right; omega

namespace Lift

variable {n i g k : Nat}

theorem shallow (w : Lift n i g) (small : 2*k+4 ≤ n) (positive : 1 ≤ k)
    (h : (2 ≤ k ∧ layer (n-3) i ≤ k-2) ∨ i = k) :
    layer n g ≤ k := by
  have up := w.up
  have extra := w.extra
  have lo := w.core
  have hi := w.fits
  have front := w.front
  have back := w.back
  unfold layer at *
  omega

theorem even_middle {m : Nat} (w : Lift (2*m) i g) (hm : 3 ≤ m) :
    g = m ↔ i = m-1 := by
  have up := w.up
  have extra := w.extra
  have left := w.front
  have right := w.back
  omega

end Lift

/-- Worst-case gate budget after the universal shallow bound. -/
structure Deep (H c q e l g r : Nat) : Prop where
  central : H = c+g
  removed : c ≤ 3
  shallow : 172 ≤ q
  total : q+e+l+g+r = 300
  permanent : 8 ≤ e
  separated : g ≤ l+r+3

theorem deep {H c q e l g r : Nat} (h : Deep H c q e l g r) (large : 64 ≤ H) :
    H = 64 ∧ c = 3 ∧ g = 61 ∧ e ≤ 9 ∧ 119 ≤ l+g+r ∧
      ((q = 172 ∧ e = 8 ∧ l+r = 59) ∨ (q = 172 ∧ e = 9 ∧ l+r = 58) ∨
       (q = 173 ∧ e = 8 ∧ l+r = 58)) := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  omega

theorem free_bound {e a b c : Nat} (low : e ≤ 9)
    (stay : 33 ≤ e+a+b+c) (disjoint : a+b+c ≤ 25) :
    (a+b+c = 24 ∧ e = 9) ∨ (a+b+c = 25 ∧ 8 ≤ e) := by omega

/-- Number of gates 12 to 14 available to internal meetings when all 25
labels are grouped. The only possible partitions are tested separately. -/
theorem no_free {s t u a b c : Nat} (total : a+b+c = 25)
    (caps : a ≤ 11 ∧ b ≤ 11 ∧ c ≤ 11)
    (need : 119 ≤ s+t+u+3*(13-a)+3*(13-b)+3*(13-c)) :
    77 ≤ s+t+u := by omega

theorem occupancy {h₀ h₁ h₂ r₀ r₁ r₂ w₀ w₁ w₂ : Nat}
    (h : h₀+h₁+h₂ = 47) (r : r₀+r₁+r₂ ≤ 17)
    (hw₀ : w₀+r₀ = 2*h₀) (hw₁ : w₁+r₁ = 2*h₁) (hw₂ : w₂+r₂ = 2*h₂) :
    77 ≤ w₀+w₁+w₂ ∧ w₀+w₁+w₂+r₀+r₁+r₂ = 94 := by omega

/-- A U event and a V event cannot occupy the same arc, gate and local cell.
The two coordinates count U's in the adjacent prefix lengths. -/
theorem cell_conflict {i j : Nat} (same : i = j) (range : 1 ≤ i)
    (order : (i-1 ≥ j ∧ i+1 ≥ j) ∨ (j ≥ i-1 ∧ j ≥ i+1)) : False := by omega

end H28.Budget
