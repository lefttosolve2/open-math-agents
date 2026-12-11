import OMAReductions.R_oeis_a211995_R1
import Mathlib
namespace OMA.R_oeis_a211995_R1_H1_R1
open OMA.S_oeis_a211995
def H1 : Prop := ∀ n : ℕ, n ≤ 42 → 2 < n → n = 3 → 0 < a n
def H2 : Prop := ∀ n : ℕ, n ≤ 42 → 2 < n → n ≠ 3 → 0 < a n
theorem main : H1 → H2 → OMA.R_oeis_a211995_R1.H1 := by
  intro h1 h2 n h42 h2n
  by_cases h : n = 3
  · exact h1 n h42 h2n h
  · exact h2 n h42 h2n h
end OMA.R_oeis_a211995_R1_H1_R1
