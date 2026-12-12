import OMAReductions.R_oeis_a069360_R1
import Mathlib

open Finset

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a069360_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 2000 < n → n % 2 = 0 → n = 2002 → 0 < OMA.S_oeis_a069360.a n
def H2 : Prop := ∀ n : ℕ, 2000 < n → n % 2 = 0 → n ≠ 2002 → 0 < OMA.S_oeis_a069360.a n
theorem main : H1 → H2 → OMA.R_oeis_a069360_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 2002
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a069360_R1_H1_R1
