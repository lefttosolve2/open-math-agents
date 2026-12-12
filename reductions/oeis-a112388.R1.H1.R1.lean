import OMAReductions.R_oeis_a112388_R1
import Mathlib
namespace OMA.R_oeis_a112388_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 168 < n → n ≤ 10168 → n = 169 → OMA.S_oeis_a112388.ContainsEveryDigit (2 ^ n)
def H2 : Prop := ∀ n : ℕ, 168 < n → n ≤ 10168 → n ≠ 169 → OMA.S_oeis_a112388.ContainsEveryDigit (2 ^ n)
theorem main : H1 → H2 → OMA.R_oeis_a112388_R1.H1 := by
  intro h1 h2 n hn h10168
  by_cases h : n = 169
  · exact h1 n hn h10168 h
  · exact h2 n hn h10168 h
end OMA.R_oeis_a112388_R1_H1_R1
