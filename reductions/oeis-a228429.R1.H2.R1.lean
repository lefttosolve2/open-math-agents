import OMAReductions.R_oeis_a228429_R1
import Mathlib

/-! Split at the least n above 300. -/

namespace OMA.R_oeis_a228429_R1_H2_R1

open OMA.S_oeis_a228429

def H1 : Prop := ∀ n : ℕ, 300 < n → n = 301 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (p 39 x + p 40 y).Prime
def H2 : Prop := ∀ n : ℕ, 300 < n → n ≠ 301 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (p 39 x + p 40 y).Prime
theorem main : H1 → H2 → OMA.R_oeis_a228429_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 301
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a228429_R1_H2_R1
