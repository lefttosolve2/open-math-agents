import OMAReductions.R_oeis_a349787_R1
import Mathlib

/-! Split at the least n at or above 2. -/

namespace OMA.R_oeis_a349787_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 250 → n = 2 →
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 250 → n ≠ 2 →
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b
theorem main : H1 → H2 → OMA.R_oeis_a349787_R1.H1 := by
  intro hA hB n hn h250
  by_cases h : n = 2
  · exact hA n hn h250 h
  · exact hB n hn h250 h
end OMA.R_oeis_a349787_R1_H1_R1
