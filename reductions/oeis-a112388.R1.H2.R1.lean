import OMAReductions.R_oeis_a112388_R1
import Mathlib
namespace OMA.R_oeis_a112388_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 10168 < n → n = 10169 → OMA.S_oeis_a112388.ContainsEveryDigit (2 ^ n)
def H2 : Prop := ∀ n : ℕ, 10168 < n → n ≠ 10169 → OMA.S_oeis_a112388.ContainsEveryDigit (2 ^ n)
theorem main : H1 → H2 → OMA.R_oeis_a112388_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 10169
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a112388_R1_H2_R1
