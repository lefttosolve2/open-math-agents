import OMAReductions.R_oeis_a399907_R1
import Mathlib
namespace OMA.R_oeis_a399907_R1_H2_R1

open OMA.S_oeis_a399907

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n = 4 → (a n : ℤ) = (A399908 n : ℤ) - 1
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≠ 4 → (a n : ℤ) = (A399908 n : ℤ) - 1
theorem main : H1 → H2 → OMA.R_oeis_a399907_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 4
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a399907_R1_H2_R1
