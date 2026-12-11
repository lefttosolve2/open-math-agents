import OMAReductions.R_oeis_a301891_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a301891_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 200 → n = 1 → ∃ x y z w k : ℕ, 2 * n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 3 * y + 5 * z + 15 * w = 4 ^ k
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ 200 → n ≠ 1 → ∃ x y z w k : ℕ, 2 * n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 3 * y + 5 * z + 15 * w = 4 ^ k
theorem main : H1 → H2 → OMA.R_oeis_a301891_R1.H1 := by
  intro h1 h2 n hn h200
  by_cases h : n = 1
  · exact h1 n hn h200 h
  · exact h2 n hn h200 h
end OMA.R_oeis_a301891_R1_H1_R1
