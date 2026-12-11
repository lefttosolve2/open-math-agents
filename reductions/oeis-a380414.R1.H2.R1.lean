import OMAReductions.R_oeis_a380414_R1
import Mathlib
namespace OMA.R_oeis_a380414_R1_H2_R1
open OMA.S_oeis_a380414
def H1 : Prop := ∀ n : ℕ, 1110 ≤ n → n = 1110 → a n = 4
def H2 : Prop := ∀ n : ℕ, 1110 ≤ n → n ≠ 1110 → a n = 4
theorem main : H1 → H2 → OMA.R_oeis_a380414_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1110
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a380414_R1_H2_R1
