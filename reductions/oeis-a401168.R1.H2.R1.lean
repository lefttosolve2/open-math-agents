import OMAReductions.R_oeis_a401168_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a401168_R1_H2_R1

open OMA.S_oeis_a401168

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → ∀ m ∈ {k : ℕ | 2 * x n ^ k / (1 + x n ^ (2 * k)) < 1 / 2}, (⌊Real.log (2 + Real.sqrt 3) * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2)⌋₊ + 1) ≤ m
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → ∀ m ∈ {k : ℕ | 2 * x n ^ k / (1 + x n ^ (2 * k)) < 1 / 2}, (⌊Real.log (2 + Real.sqrt 3) * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2)⌋₊ + 1) ≤ m
theorem main : H1 → H2 → OMA.R_oeis_a401168_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 1
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a401168_R1_H2_R1
