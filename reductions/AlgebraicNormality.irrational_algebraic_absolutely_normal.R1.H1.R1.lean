import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1
import Mathlib

/-! Split at the least admissible base. -/

namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H1_R1

open AlgebraicNormality NormalNumber

def H1 : Prop := ∀ (b : ℕ), 2 ≤ b → b = 2 → ∀ (x : ℝ) (r : ℚ), r ≠ 0 →
        IsNormalInBase b x → IsNormalInBase b ((r : ℝ) * x)
def H2 : Prop := ∀ (b : ℕ), 2 ≤ b → b ≠ 2 → ∀ (x : ℝ) (r : ℚ), r ≠ 0 →
        IsNormalInBase b x → IsNormalInBase b ((r : ℝ) * x)
theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1.H1 := by
  intro hA hB b hb
  by_cases h : b = 2
  · exact hA b hb h
  · exact hB b hb h
end OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H1_R1
