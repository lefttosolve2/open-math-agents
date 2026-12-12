import OMAReductions.R_oeis_a230140_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a230140_R1_H1_R1

open OMA.S_oeis_a230140

def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 2 < n → n = 3 → ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
        InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1)
def H2 : Prop := ∀ n : ℕ, n ≤ 200 → 2 < n → n ≠ 3 → ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
        InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1)
theorem main : H1 → H2 → OMA.R_oeis_a230140_R1.H1 := by
  intro hA hB n h200 h2
  by_cases h : n = 3
  · exact hA n h200 h2 h
  · exact hB n h200 h2 h
end OMA.R_oeis_a230140_R1_H1_R1
