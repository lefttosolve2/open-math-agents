import OMAReductions.R_oeis_a299439_R1
import Mathlib

/-! Split at the least n in the range. -/

namespace OMA.R_oeis_a299439_R1_H3_R1

open OMA.S_oeis_a299439

def H1 : Prop := ∀ n : ℕ, 444 < n → n < 4354 → n = 445 → ¬ IsLeast {k : ℕ | Represents k n} n
def H2 : Prop := ∀ n : ℕ, 444 < n → n < 4354 → n ≠ 445 → ¬ IsLeast {k : ℕ | Represents k n} n
theorem main : H1 → H2 → OMA.R_oeis_a299439_R1.H3 := by
  intro hA hB n h444 h4354
  by_cases h : n = 445
  · exact hA n h444 h4354 h
  · exact hB n h444 h4354 h
end OMA.R_oeis_a299439_R1_H3_R1
