import OMAReductions.R_oeis_a259544_R2
import Mathlib

open OMA.S_oeis_a259544

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a259544_R2_H1_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → (a n < 2 ^ (n - 1) ↔ n = 4)
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → (a n < 2 ^ (n - 1) ↔ n = 4)
theorem main : H1 → H2 → OMA.R_oeis_a259544_R2.H1 := by
  intro hA hB n
  intro h1
  by_cases h : n = 1
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a259544_R2_H1_R1
