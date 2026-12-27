module

public import Std

@[expose] public section

/-!
The three sorted lengths have sum 24 or 25. Enumerate the second and third
as elements of Fin 12 and recover the first by subtraction. For sum 25
each of the six small-gate counts belongs to Fin 2. All finite implications
below are decided by kernel reduction.
-/
namespace H28.Lengths

def pairs (n : Nat) := n * (n-1) / 2

@[simp] theorem pairs_zero : pairs 0 = 0 := rfl

theorem pairs_succ (n : Nat) : pairs (n+1) = pairs n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (n.succ.succ * n.succ) / 2 = n.succ * n / 2 + n.succ
    rw [Nat.succ_mul, Nat.mul_succ, Nat.add_assoc, ← Nat.two_mul,
      Nat.add_mul_div_left _ _ (by decide)]

theorem twice (n : Nat) : 2 * pairs n = n*n - n := by
  have h : 2 * pairs n + n = n*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pairs_succ, Nat.mul_add, Nat.succ_mul n n.succ, Nat.mul_succ n n]
      omega
  omega

def cap (m k a b e f : Nat) :=
  pairs k - pairs (k - max (3+e) (14-m-b)) - pairs (k - max (3+f) (14-m-a))

private theorem free_cases : ∀ b c : Fin 12,
    let a := 24 - b.val - c.val
    a ≤ b.val → b.val ≤ c.val →
    cap 1 a c b 0 0 + cap 1 b a c 0 0 + cap 1 c b a 0 0 + 24 ≤ 90 := by
  decide +kernel

theorem free {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) (hi : c ≤ 11) (n : a+b+c=24) :
    cap 1 a c b 0 0 + cap 1 b a c 0 0 + cap 1 c b a 0 0 + 24 ≤ 90 := by
  have eq : 24 - b - c = a := by omega
  have h := free_cases ⟨b,by omega⟩ ⟨c,by omega⟩
  simp only [eq] at h
  exact h ab bc

private theorem full_cases : ∀ b c : Fin 12,
    let a := 25 - b.val - c.val
    a ≤ b.val → b.val ≤ c.val →
    ∀ d e f p q r : Fin 2, d.val+e.val+f.val+p.val+q.val+r.val ≤ 1 →
    77 ≤ cap 0 a c b d e + cap 0 b a c f p + cap 0 c b a q r →
    (a=7 ∧ b.val=9 ∧ c.val=9) ∨ (a=8 ∧ b.val=8 ∧ c.val=9) := by
  decide +kernel

theorem full {a b c d e f p q r : Nat} (ab : a ≤ b) (bc : b ≤ c) (hi : c ≤ 11)
    (n : a+b+c=25) (small : d+e+f+p+q+r ≤ 1)
    (big : 77 ≤ cap 0 a c b d e + cap 0 b a c f p + cap 0 c b a q r) :
    (a=7 ∧ b=9 ∧ c=9) ∨ (a=8 ∧ b=8 ∧ c=9) := by
  have eq : 25 - b - c = a := by omega
  have h := full_cases ⟨b,by omega⟩ ⟨c,by omega⟩
  simp only [eq] at h
  exact h ab bc ⟨d,by omega⟩ ⟨e,by omega⟩ ⟨f,by omega⟩
    ⟨p,by omega⟩ ⟨q,by omega⟩ ⟨r,by omega⟩ small big

end H28.Lengths
