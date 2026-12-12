import OMAReductions.R_oeis_a248186_R1
import Mathlib

/-! Split at the least n above 2. -/

namespace OMA.R_oeis_a248186_R1_H1_R1

open OMA.S_oeis_a248186

def H1 : Prop := ∀ n : ℕ, 2 < n → n = 3 → (⌊threshold n - 1⌋₊) ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℝ)^3}
def H2 : Prop := ∀ n : ℕ, 2 < n → n ≠ 3 → (⌊threshold n - 1⌋₊) ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℝ)^3}
theorem main : H1 → H2 → OMA.R_oeis_a248186_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 3
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a248186_R1_H1_R1
