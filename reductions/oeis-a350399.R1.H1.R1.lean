import OMAReductions.R_oeis_a350399_R1
import Mathlib
namespace OMA.R_oeis_a350399_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 22000 → n = 3 → 0 < OMA.S_oeis_a350399.a n
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 22000 → n ≠ 3 → 0 < OMA.S_oeis_a350399.a n
theorem main : H1 → H2 → OMA.R_oeis_a350399_R1.H1 := by
  intro h1 h2 n h3 h22000
  by_cases h : n = 3
  · exact h1 n h3 h22000 h
  · exact h2 n h3 h22000 h
end OMA.R_oeis_a350399_R1_H1_R1
