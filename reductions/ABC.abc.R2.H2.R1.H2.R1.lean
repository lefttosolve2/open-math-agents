import OMAReductions.R_ABC_abc_R2_H2_R1
import Mathlib

/-! Split at the least positive k. -/

namespace OMA.R_ABC_abc_R2_H2_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k = 1 → ∃ M : ℕ, ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
        ((ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v : ℕ) : ℝ) ^
          (1 + (1 : ℝ) / (k : ℝ)) < (v : ℝ) ^ 4 → v ≤ M
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → k ≠ 1 → ∃ M : ℕ, ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
        ((ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v : ℕ) : ℝ) ^
          (1 + (1 : ℝ) / (k : ℝ)) < (v : ℝ) ^ 4 → v ≤ M
theorem main : H1 → H2 → OMA.R_ABC_abc_R2_H2_R1.H2 := by
  intro hA hB k hk
  by_cases h : k = 1
  · exact hA k hk h
  · exact hB k hk h
end OMA.R_ABC_abc_R2_H2_R1_H2_R1
