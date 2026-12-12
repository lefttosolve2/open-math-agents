import OMAReductions.R_oeis_a120299_R1
import Mathlib

/-! Split at the least n at or above 2. -/

namespace OMA.R_oeis_a120299_R1_H1_R1

open OMA.S_oeis_a120299

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 20 → n = 2 → a n = gpf (c n)
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 20 → n ≠ 2 → a n = gpf (c n)
theorem main : H1 → H2 → OMA.R_oeis_a120299_R1.H1 := by
  intro hA hB n hn h20
  by_cases h : n = 2
  · exact hA n hn h20 h
  · exact hB n hn h20 h
end OMA.R_oeis_a120299_R1_H1_R1
