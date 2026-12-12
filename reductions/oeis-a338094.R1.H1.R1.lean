import OMAReductions.R_oeis_a338094_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a338094_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 300 → n = 1 → ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
        2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ 300 → n ≠ 1 → ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
        2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2
theorem main : H1 → H2 → OMA.R_oeis_a338094_R1.H1 := by
  intro hA hB n hn h300
  by_cases h : n = 1
  · exact hA n hn h300 h
  · exact hB n hn h300 h
end OMA.R_oeis_a338094_R1_H1_R1
