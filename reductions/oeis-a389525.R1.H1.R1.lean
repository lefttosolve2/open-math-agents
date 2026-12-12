import OMAReductions.R_oeis_a389525_R1
import Mathlib

/-! Split at the least n in the window. -/

namespace OMA.R_oeis_a389525_R1_H1_R1

open OMA.S_oeis_a389525

def H1 : Prop := ∀ n : ℕ, 3200 < n → n ≤ 7700000 → n = 3201 → ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
        2*n+1 = prime (i^2) + prime (j^2) + prime (k^2) + 2*prime (m^2)
def H2 : Prop := ∀ n : ℕ, 3200 < n → n ≤ 7700000 → n ≠ 3201 → ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
        2*n+1 = prime (i^2) + prime (j^2) + prime (k^2) + 2*prime (m^2)
theorem main : H1 → H2 → OMA.R_oeis_a389525_R1.H1 := by
  intro hA hB n h3200 h770
  by_cases h : n = 3201
  · exact hA n h3200 h770 h
  · exact hB n h3200 h770 h
end OMA.R_oeis_a389525_R1_H1_R1
