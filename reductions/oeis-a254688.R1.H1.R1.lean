import OMAReductions.R_oeis_a254688_R1
import Mathlib

/-! Split at the least admissible n (implication-bodied, split var bound before it). -/

namespace OMA.R_oeis_a254688_R1_H1_R1

open OMA.S_oeis_a254688

def H1 : Prop := ∀ n : ℕ, n ≤ 200 → n = 4 →
        (1 ≤ n → n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ) →
        ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime)
def H2 : Prop := ∀ n : ℕ, n ≤ 200 → n ≠ 4 →
        (1 ≤ n → n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ) →
        ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime)
theorem main : H1 → H2 → OMA.R_oeis_a254688_R1.H1 := by
  intro hA hB n h200
  by_cases h : n = 4
  · exact hA n h200 h
  · exact hB n h200 h
end OMA.R_oeis_a254688_R1_H1_R1
