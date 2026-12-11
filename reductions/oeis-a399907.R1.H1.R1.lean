import OMAReductions.R_oeis_a399907_R1
import Mathlib
namespace OMA.R_oeis_a399907_R1_H1_R1

open OMA.S_oeis_a399907

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n = 2 → ∃! m : ℕ, 0 < m ∧ ∀ k : ℕ, row n k ≠ m
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 2 → ∃! m : ℕ, 0 < m ∧ ∀ k : ℕ, row n k ≠ m
theorem main : H1 → H2 → OMA.R_oeis_a399907_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 2
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a399907_R1_H1_R1
