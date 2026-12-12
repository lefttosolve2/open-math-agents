import OMAReductions.R_oeis_a240713_R1
import Mathlib

/-! Split the tail at its first value. -/

namespace OMA.R_oeis_a240713_R1_H2_R1

open OMA.S_oeis_a240713

def H1 : Prop := ∀ n : ℕ, 300 < n → n = 301 → ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧ (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)
def H2 : Prop := ∀ n : ℕ, 300 < n → n ≠ 301 → ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧ (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)
theorem main : H1 → H2 → OMA.R_oeis_a240713_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 301
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a240713_R1_H2_R1
