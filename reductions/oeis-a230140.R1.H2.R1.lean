import OMAReductions.R_oeis_a230140_R1
import Mathlib

/-! Split the tail at its first value. -/

namespace OMA.R_oeis_a230140_R1_H2_R1

open OMA.S_oeis_a230140

def H1 : Prop := ∀ n : ℕ, 200 < n → 2 < n → n = 201 → ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
        InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1)
def H2 : Prop := ∀ n : ℕ, 200 < n → 2 < n → n ≠ 201 → ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
        InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1)
theorem main : H1 → H2 → OMA.R_oeis_a230140_R1.H2 := by
  intro hA hB n h200 h2
  by_cases h : n = 201
  · exact hA n h200 h2 h
  · exact hB n h200 h2 h
end OMA.R_oeis_a230140_R1_H2_R1
