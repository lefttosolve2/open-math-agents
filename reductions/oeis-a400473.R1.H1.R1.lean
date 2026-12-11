import OMAReductions.R_oeis_a400473_R1
import Mathlib
namespace OMA.R_oeis_a400473_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → ∃ d : ℕ, OMA.S_oeis_a400473.Qualifies (OMA.S_oeis_a400473.primorial n) d ∧ d < OMA.S_oeis_a400473.primeAt n
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → ∃ d : ℕ, OMA.S_oeis_a400473.Qualifies (OMA.S_oeis_a400473.primorial n) d ∧ d < OMA.S_oeis_a400473.primeAt n
theorem main : H1 → H2 → OMA.R_oeis_a400473_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a400473_R1_H1_R1
