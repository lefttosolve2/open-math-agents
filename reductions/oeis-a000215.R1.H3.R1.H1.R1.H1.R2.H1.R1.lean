import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2_H1_R1

def H1 : Prop := ∀ t : ℕ, Odd t → 1 < t → t = 3 → ∀ s : ℕ, 16 * t ^ 2 + 1 ≠ s ^ 2
def H2 : Prop := ∀ t : ℕ, Odd t → 1 < t → t ≠ 3 → ∀ s : ℕ, 16 * t ^ 2 + 1 ≠ s ^ 2
theorem main : H1 → H2 → OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2.H1 := by
  intro hA hB t
  intro h1
  intro h2
  by_cases h : t = 3
  · exact hA t h1 h2 h
  · exact hB t h1 h2 h
end OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2_H1_R1
