import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R2
import Mathlib

/-! Split at the least admissible x. -/

namespace OMA.R_Andrica_andrica_conjecture_R1_H2_R2_H1_R1

def H1 : Prop := ∀ x : ℕ, 2 ≤ x → x = 2 →
        Chebyshev.psi (↑(x ^ 2 : ℕ) : ℝ) <
          Chebyshev.psi (↑(x * (x + 1) - 1 : ℕ) : ℝ)
def H2 : Prop := ∀ x : ℕ, 2 ≤ x → x ≠ 2 →
        Chebyshev.psi (↑(x ^ 2 : ℕ) : ℝ) <
          Chebyshev.psi (↑(x * (x + 1) - 1 : ℕ) : ℝ)
theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1_H2_R2.H1 := by
  intro hA hB x h2
  by_cases h : x = 2
  · exact hA x h2 h
  · exact hB x h2 h
end OMA.R_Andrica_andrica_conjecture_R1_H2_R2_H1_R1
