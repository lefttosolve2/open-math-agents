import OMAReductions.R_oeis_a230243_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a230243_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 4 < n → n ≤ 1004 → n = 5 →
        ∃ p : ℕ, p < n ∧ p.Prime ∧ (3 * p + 8).Prime ∧ ((p - 1) * n + 1).Prime
def H2 : Prop := ∀ n : ℕ, 4 < n → n ≤ 1004 → n ≠ 5 →
        ∃ p : ℕ, p < n ∧ p.Prime ∧ (3 * p + 8).Prime ∧ ((p - 1) * n + 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a230243_R1.H1 := by
  intro hA hB n h4 h1004
  by_cases h : n = 5
  · exact hA n h4 h1004 h
  · exact hB n h4 h1004 h
end OMA.R_oeis_a230243_R1_H1_R1
