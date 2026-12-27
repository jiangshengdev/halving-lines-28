module

public import H28.Reduction
public import H28.Finite.Terminal
public import H28.Affine
public import H28.Local.Unordered

@[expose] public section

/-!
The maximum number of halving lines in a general-position set of 28
real points. Both the exclusion of any larger value and a witness at
the claimed value are closed theorems. No convex-hull or incidence
assumptions occur except the absence of collinear triples.
-/

namespace H28

theorem finite_exclusion : FiniteExclusion := Finite.terminal

theorem no_critical {α : Type} {s : Finset α} (w : Sweep s) (W : Window w.L) :
    ¬ Critical w W :=
  no_critical_of_finite finite_exclusion w W

/-- The stronger central-gate inequality is independent of geometry. -/
theorem word_upper {α : Type} {s : Finset α} (w : Sweep s) (n : s.card = 28) :
    w.count (fun g => g = 14) ≤ 63 :=
  word_upper_of_finite finite_exclusion w n

theorem upper (s : Finset Point) (n : s.card = 28) (gp : GeneralPosition s) :
    halvingCount s ≤ 63 := by
  obtain ⟨w,e⟩ := real_to_word s n gp
  exact e.trans_le (word_upper w n)

/-- The original target, using the number of unordered halving pairs. -/
theorem h28 : IsGreatest Possible 63 :=
  target_iff.mpr ⟨lower,upper⟩

/-- The named target in H28.Statement. -/
theorem target : Target := h28

/-- The count made directly with two-element sets of endpoints. -/
theorem h28_unordered : IsGreatest
    {m : ℕ | ∃ s : Finset (ℝ × ℝ), s.card = 28 ∧ GeneralPosition s ∧
      (Local.unordered s).card = m} 63 := by
  rw [Local.possible_unordered]
  exact h28

theorem lines_upper (s : Finset Point) (n : s.card = 28) (gp : GeneralPosition s) :
    (halvingLines s).card ≤ 63 :=
  (line_count s gp).trans_le (upper s n gp)

theorem witness_lines : (halvingLines witness).card = 63 :=
  (line_count witness witness_gp).trans witness_count

/-- The same result counting distinct lines as subsets of the plane. -/
theorem h28_lines : IsGreatest LinePossible 63 := by
  rw [line_possible]
  exact h28

/-- Expose both parts of the assertion without the `IsGreatest` shorthand. -/
theorem h28_explicit :
    (∀ s : Finset (ℝ × ℝ), s.card = 28 → GeneralPosition s → (halvingLines s).card ≤ 63) ∧
    witness.card = 28 ∧ GeneralPosition witness ∧ (halvingLines witness).card = 63 :=
  ⟨lines_upper, witness_card, witness_gp, witness_lines⟩

/-- All nonconstant real affine equations are allowed. Count equal zero sets
only once. In the first conjunct each set of lines has an explicit finite
cardinality at most 63. The second conjunct realizes 63. -/
theorem h28_affine :
    (∀ s : Finset (ℝ × ℝ), s.card = 28 → GeneralPosition s →
      ∃ m ≤ 63, Nonempty (↥(affineLines s) ≃ Fin m)) ∧
    witness.card = 28 ∧ GeneralPosition witness ∧
      Nonempty (↥(affineLines witness) ≃ Fin 63) := by
  refine ⟨fun s n gp => ⟨halvingCount s, upper s n gp, affineLines_equiv n gp⟩,
    witness_card, witness_gp, ?_⟩
  exact witness_count ▸ affineLines_equiv witness_card witness_gp

end H28
