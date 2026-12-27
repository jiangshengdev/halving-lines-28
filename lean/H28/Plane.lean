module

public import H28.Result

@[expose] public section

/-! The full statement written with ordinary real arithmetic, finite
sets and equality of subsets of the plane. It contains no problem-specific
definitions, witness assumptions, word models or certificate hypotheses. -/
namespace H28
open scoped Classical

theorem halving_lines_28 :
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
  constructor
  · exact ⟨witness, witness_card, witness_gp, halvingLines witness, witness_lines,
      fun _ => (mem_affineLines witness_card).symm⟩
  · rintro m ⟨s,n,gp,t,rfl,all⟩
    have eq : t = halvingLines s := by
      ext ℓ
      exact (all ℓ).trans (mem_affineLines n)
    rw [eq]
    exact lines_upper s n gp

end H28
