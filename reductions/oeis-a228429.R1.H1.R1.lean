import OMAReductions.R_oeis_a228429_R1
import Mathlib

/-! Split at the least n above 1. -/

namespace OMA.R_oeis_a228429_R1_H1_R1

open OMA.S_oeis_a228429

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 300 → n = 2 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (p 39 x + p 40 y).Prime
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 300 → n ≠ 2 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (p 39 x + p 40 y).Prime
theorem main : H1 → H2 → OMA.R_oeis_a228429_R1.H1 := by
  intro hA hB n hn h300
  by_cases h : n = 2
  · exact hA n hn h300 h
  · exact hB n hn h300 h
end OMA.R_oeis_a228429_R1_H1_R1
