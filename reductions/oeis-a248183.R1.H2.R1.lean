import OMAReductions.R_oeis_a248183_R1
import Mathlib

/-! Split at the least n above 1. -/

namespace OMA.R_oeis_a248183_R1_H2_R1

open OMA.S_oeis_a248183

def H1 : Prop := ∀ n : ℕ, 1 < n → n = 2 → ∀ m ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℚ)^2}, (proposal n) ≤ m
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≠ 2 → ∀ m ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℚ)^2}, (proposal n) ≤ m
theorem main : H1 → H2 → OMA.R_oeis_a248183_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 2
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a248183_R1_H2_R1
