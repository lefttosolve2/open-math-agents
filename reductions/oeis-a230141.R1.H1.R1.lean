import OMAReductions.R_oeis_a230141_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a230141_R1_H1_R1

open OMA.S_oeis_a230141

def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 200 → n = 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ y ≤ z ∧ x + y + z = n ∧ InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1) ∧ (6 * (y + z) + 1).Prime
def H2 : Prop := ∀ n : ℕ, 2 < n → n ≤ 200 → n ≠ 3 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ y ≤ z ∧ x + y + z = n ∧ InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1) ∧ (6 * (y + z) + 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a230141_R1.H1 := by
  intro hA hB n h2 h200
  by_cases h : n = 3
  · exact hA n h2 h200 h
  · exact hB n h2 h200 h
end OMA.R_oeis_a230141_R1_H1_R1
