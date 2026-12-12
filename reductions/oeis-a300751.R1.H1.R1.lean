import OMAReductions.R_oeis_a300751_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a300751_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, n ≤ 250 → 0 < n → n = 1 → ∃ x y z w : ℕ,
        n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
          IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)
def H2 : Prop := ∀ n : ℕ, n ≤ 250 → 0 < n → n ≠ 1 → ∃ x y z w : ℕ,
        n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
          IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)
theorem main : H1 → H2 → OMA.R_oeis_a300751_R1.H1 := by
  intro hA hB n h250 hn
  by_cases h : n = 1
  · exact hA n h250 hn h
  · exact hB n h250 hn h
end OMA.R_oeis_a300751_R1_H1_R1
