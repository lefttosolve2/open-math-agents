import OMAReductions.R_oeis_a247602_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a247602_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 11 → n = 1 → ∃ m : ℕ, 0 < m ∧ (m*n).primeCounting = (m+n).totient
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 11 → n ≠ 1 → ∃ m : ℕ, 0 < m ∧ (m*n).primeCounting = (m+n).totient
theorem main : H1 → H2 → OMA.R_oeis_a247602_R1.H1 := by
  intro hA hB n h1 h11
  by_cases h : n = 1
  · exact hA n h1 h11 h
  · exact hB n h1 h11 h
end OMA.R_oeis_a247602_R1_H1_R1
