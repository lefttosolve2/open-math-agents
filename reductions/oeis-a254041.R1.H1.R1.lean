import OMAReductions.R_oeis_a254041_R1
import Mathlib

/-! Split at the least n above 4 (the split variable is bound before the arrow). -/

namespace OMA.R_oeis_a254041_R1_H1_R1

open OMA.S_oeis_a254041

def H1 : Prop := ∀ n : ℕ, n ≤ 300 → n = 5 →
        (4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n)
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → n ≠ 5 →
        (4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n)
theorem main : H1 → H2 → OMA.R_oeis_a254041_R1.H1 := by
  intro hA hB n h300
  by_cases h : n = 5
  · exact hA n h300 h
  · exact hB n h300 h
end OMA.R_oeis_a254041_R1_H1_R1
