import OMAReductions.R_oeis_a159700_R1
import Mathlib
namespace OMA.R_oeis_a159700_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 2104 < n → n ≤ 10000 → n = 2105 → 1 ≤ OMA.S_oeis_a159700.a n
def H2 : Prop := ∀ n : ℕ, 2104 < n → n ≤ 10000 → n ≠ 2105 → 1 ≤ OMA.S_oeis_a159700.a n
theorem main : H1 → H2 → OMA.R_oeis_a159700_R1.H1 := by
  intro h1 h2 n hn h10000
  by_cases h : n = 2105
  · exact h1 n hn h10000 h
  · exact h2 n hn h10000 h
end OMA.R_oeis_a159700_R1_H1_R1
