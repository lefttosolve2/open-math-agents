import OMAReductions.R_oeis_a392775_R1
import Mathlib
namespace OMA.R_oeis_a392775_R1_H3_R1
open OMA.S_oeis_a392775
def H1 : Prop := ∀ n : ℕ, 1 < n → n = 2 → (a n).Prime
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≠ 2 → (a n).Prime
theorem main : H1 → H2 → OMA.R_oeis_a392775_R1.H3 := by
  intro h1 h2 n hn
  by_cases h : n = 2
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a392775_R1_H3_R1
