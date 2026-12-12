import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1
import Mathlib

/-! Split at the least admissible base. -/

namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H2_R1

open AlgebraicNormality NormalNumber

def H1 : Prop := ∀ (b k : ℕ), 2 ≤ b → 1 ≤ k → b = 2 → ∀ x : ℝ,
        IsNormalInBase b x → IsNormalInBase (b ^ k) x
def H2 : Prop := ∀ (b k : ℕ), 2 ≤ b → 1 ≤ k → b ≠ 2 → ∀ x : ℝ,
        IsNormalInBase b x → IsNormalInBase (b ^ k) x
theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1.H2 := by
  intro hA hB b k hb hk
  by_cases h : b = 2
  · exact hA b k hb hk h
  · exact hB b k hb hk h
end OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H2_R1
