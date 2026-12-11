import OMAReductions.R_oeis_a303363_R1
import Mathlib
namespace OMA.R_oeis_a303363_R1_H1_R1
open OMA.S_oeis_a303363
def H1 : Prop := ∀ n : ℕ, n ≤ 41 → n = 2 → (1 < n → 0 < a n)
def H2 : Prop := ∀ n : ℕ, n ≤ 41 → n ≠ 2 → (1 < n → 0 < a n)
theorem main : H1 → H2 → OMA.R_oeis_a303363_R1.H1 := by
  intro h1 h2 n h41
  by_cases h : n = 2
  · exact h1 n h41 h
  · exact h2 n h41 h
end OMA.R_oeis_a303363_R1_H1_R1
