import OMAReductions.R_oeis_a248186_R1
import Mathlib

/-! Split at the least n above 2. -/

namespace OMA.R_oeis_a248186_R1_H2_R1

open OMA.S_oeis_a248186

def H1 : Prop := ∀ n : ℕ, 2 < n → n = 3 → ∀ m ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℝ)^3}, (⌊threshold n - 1⌋₊) ≤ m
def H2 : Prop := ∀ n : ℕ, 2 < n → n ≠ 3 → ∀ m ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℝ)^3}, (⌊threshold n - 1⌋₊) ≤ m
theorem main : H1 → H2 → OMA.R_oeis_a248186_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 3
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a248186_R1_H2_R1
