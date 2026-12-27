module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

public section

/-!
# The maximum number of halving lines on 28 points

For a set of 28 real points with no three collinear, count the distinct
affine lines whose two open half-planes each contain 13 of the points.
Exactly two points are then on the line. Lines are sets of points, so
rescaling an equation cannot change the count. The greatest attainable
count is 63. This asserts both an upper bound and existence of a witness.
-/
open scoped Classical

/-- The sharp bound for general position, with no other geometric restriction. -/
theorem PalomarH28.maximum :
    IsGreatest {m : ℕ | ∃ s : Finset (ℝ × ℝ),
      s.card = 28 ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
        (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0) ∧
      ∃ lines : Finset (Set (ℝ × ℝ)), lines.card = m ∧
        ∀ ℓ : Set (ℝ × ℝ), ℓ ∈ lines ↔
          ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
          ℓ = {p | A*p.1 + B*p.2 + C = 0} ∧
          (s.filter fun p => 0 < A*p.1 + B*p.2 + C).card = 13 ∧
          (s.filter fun p => A*p.1 + B*p.2 + C < 0).card = 13} 63 := by
  sorry
