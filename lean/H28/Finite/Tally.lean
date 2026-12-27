module

public import H28.Finite.Cells

@[expose] public section

/-! First-failure counts on the full Cartesian product.
The five counts use base 100000. A single survivor contributes 10^20,
so a smaller checked total already suffices for exclusion. -/
set_option autoImplicit false
namespace H28.Finite.Profile

def blocked (a b c g x y z : Nat) :=
  pair a g y z || pair b g z x || pair c g x y

def classify (a b c w x y z : Nat) : Nat :=
  if w + marks x + marks y + marks z != 94 then 1
  else if blocked a b c 13 x y z then 100000
  else if blocked a b c 12 x y z then 10000000000
  else if blocked a b c 14 x y z then 1000000000000000
  else 100000000000000000000

def sumOver (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | h::t => f h + sumOver f t

def grid (f : Nat → Nat → Nat → Nat) (x y z : List Nat) : Nat :=
  sumOver (fun i => sumOver (fun j => sumOver (f i j) z) y) x

def tally (a b c w : Nat) := grid (classify a b c w)

def report (equality central left right : Nat) : Nat :=
  equality + 100000 * (central + 100000 * (left + 100000 * right))

theorem sumOver_le {f : Nat → Nat} {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    f x ≤ sumOver f xs := by
  induction xs with
  | nil => simp at hx
  | cons h t ih =>
    rw [sumOver]
    rcases List.mem_cons.mp hx with rfl|mem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)

theorem grid_le {f : Nat → Nat → Nat → Nat} {x y z : Nat} {xs ys zs : List Nat}
    (hx : x ∈ xs) (hy : y ∈ ys) (hz : z ∈ zs) : f x y z ≤ grid f xs ys zs :=
  Nat.le_trans (sumOver_le hz) (Nat.le_trans (sumOver_le (f:=fun j => sumOver (f x j) zs) hy) (sumOver_le (f:=fun i => sumOver (fun j => sumOver (f i j) zs) ys) hx))

theorem unblocked {a b c g : Nat} {l r s : List Hit}
    (a₀ : Avoid a r s) (a₁ : Avoid b s l) (a₂ : Avoid c l r)
    (hg : 12 ≤ g ∧ g ≤ 14) : blocked a b c g (mask l) (mask r) (mask s) = false := by
  simp only [blocked,avoided a₀ hg,avoided a₁ hg,avoided a₂ hg,Bool.false_or]

theorem reject {a b c w : Nat} {l r s : List Hit} {x y z : List Nat}
    (ok : tally a b c w x y z < 100000000000000000000)
    (h : w = weight l + weight r + weight s)
    (n : mid l + mid r + mid s = 47)
    (a₀ : Avoid a r s) (a₁ : Avoid b s l) (a₂ : Avoid c l r)
    (hx : mask l ∈ x) (hy : mask r ∈ y) (hz : mask s ∈ z) : False := by
  have low := Nat.lt_of_le_of_lt (grid_le (f:=classify a b c w) hx hy hz) ok
  have eq : w + marks (mask l) + marks (mask r) + marks (mask s) = 94 := by
    have := weight_eq l
    have := weight_eq r
    have := weight_eq s
    omega
  simp only [classify,eq,bne_self_eq_false,
    unblocked a₀ a₁ a₂ (show 12 ≤ 13 ∧ 13 ≤ 14 by decide),
    unblocked a₀ a₁ a₂ (show 12 ≤ 12 ∧ 12 ≤ 14 by decide),
    unblocked a₀ a₁ a₂ (show 12 ≤ 14 ∧ 14 ≤ 14 by decide)] at low
  exact (Nat.lt_irrefl _) low

end H28.Finite.Profile
