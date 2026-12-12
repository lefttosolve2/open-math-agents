import OMAReductions.R_oeis_a240713_R1
import Mathlib

/-! Split at the least admissible n above the exclusion set. -/

namespace OMA.R_oeis_a240713_R1_H1_R1

open OMA.S_oeis_a240713

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 34, 76, 229} : Finset ℕ) → n ≤ 300 → n = 11 → ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧ (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 34, 76, 229} : Finset ℕ) → n ≤ 300 → n ≠ 11 → ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧ (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)
theorem main : H1 → H2 → OMA.R_oeis_a240713_R1.H1 := by
  intro hA hB n h1 hne h300
  by_cases h : n = 11
  · exact hA n h1 hne h300 h
  · exact hB n h1 hne h300 h
end OMA.R_oeis_a240713_R1_H1_R1
