import OMAReductions.R_oeis_a317357_R1
import Mathlib

/-! Split at the least non-squarefree successor. -/

namespace OMA.R_oeis_a317357_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ Squarefree (n + 1) → n = 3 → ¬ (∑ i ∈ Finset.Icc 1 n, i ^ n) ≡ n [MOD n + 1]
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ Squarefree (n + 1) → n ≠ 3 → ¬ (∑ i ∈ Finset.Icc 1 n, i ^ n) ≡ n [MOD n + 1]
theorem main : H1 → H2 → OMA.R_oeis_a317357_R1.H1 := by
  intro h1 h2 n hn hns
  by_cases h : n = 3
  · exact h1 n hn hns h
  · exact h2 n hn hns h
end OMA.R_oeis_a317357_R1_H1_R1
