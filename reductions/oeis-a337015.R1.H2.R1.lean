import OMAReductions.R_oeis_a337015_R1
import Mathlib

/-! Split at the least composite above 1. -/

namespace OMA.R_oeis_a337015_R1_H2_R1

open OMA.S_oeis_a337015

def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → n = 4 → Real.log ((A005432 n : ℝ) / (a n : ℝ)) < ((n : ℝ) - 1) / 2
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → n ≠ 4 → Real.log ((A005432 n : ℝ) / (a n : ℝ)) < ((n : ℝ) - 1) / 2
theorem main : H1 → H2 → OMA.R_oeis_a337015_R1.H2 := by
  intro hA hB n hn hnp
  by_cases h : n = 4
  · exact hA n hn hnp h
  · exact hB n hn hnp h
end OMA.R_oeis_a337015_R1_H2_R1
