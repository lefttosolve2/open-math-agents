import OMAReductions.R_oeis_a059100_R1
import Mathlib

/-! Split at the least n at or above 2. -/

namespace OMA.R_oeis_a059100_R1_H1_R1

open OMA.S_oeis_a059100

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n = 2 →
    ((n : ℝ) ^ 2 + 2) ∈ {b : ℝ | ∃ i, (GenContFract.of (s n)).partDens.get? i = some b}
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 2 →
    ((n : ℝ) ^ 2 + 2) ∈ {b : ℝ | ∃ i, (GenContFract.of (s n)).partDens.get? i = some b}
theorem main : H1 → H2 → OMA.R_oeis_a059100_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 2
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a059100_R1_H1_R1
