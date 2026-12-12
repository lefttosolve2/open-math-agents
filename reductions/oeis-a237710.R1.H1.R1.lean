import OMAReductions.R_oeis_a237710_R1
import Mathlib

/-! Split at the least n above 2. -/

namespace OMA.R_oeis_a237710_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 100 → n = 3 → ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare (Nat.primeCounting (n - p))
def H2 : Prop := ∀ n : ℕ, 2 < n → n ≤ 100 → n ≠ 3 → ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare (Nat.primeCounting (n - p))
theorem main : H1 → H2 → OMA.R_oeis_a237710_R1.H1 := by
  intro hA hB n h2 h100
  by_cases h : n = 3
  · exact hA n h2 h100 h
  · exact hB n h2 h100 h
end OMA.R_oeis_a237710_R1_H1_R1
