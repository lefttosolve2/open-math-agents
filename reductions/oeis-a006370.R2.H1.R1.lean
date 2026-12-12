import OMAReductions.R_oeis_a006370_R2
import Mathlib

open OMA.S_oeis_a006370

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a006370_R2_H1_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → n < 1000 → n = 1 → ∃ m : ℕ, collatzStep^[m] n = 1
def H2 : Prop := ∀ n : ℕ, 0 < n → n < 1000 → n ≠ 1 → ∃ m : ℕ, collatzStep^[m] n = 1
theorem main : H1 → H2 → OMA.R_oeis_a006370_R2.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 1
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a006370_R2_H1_R1
