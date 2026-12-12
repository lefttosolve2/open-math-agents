import OMAReductions.R_oeis_a075343_R1
import Mathlib

open OMA.S_oeis_a075343 Finset

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a075343_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 0<n → n≤15000 → n = 1 → n+1 < a (n+1) - a n
def H2 : Prop := ∀ n : ℕ, 0<n → n≤15000 → n ≠ 1 → n+1 < a (n+1) - a n
theorem main : H1 → H2 → OMA.R_oeis_a075343_R1.H2 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 1
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a075343_R1_H2_R1
