import OMAReductions.R_oeis_a201560_R1
import Mathlib
namespace OMA.R_oeis_a201560_R1_H1_R1
open OMA.S_oeis_a201560
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ Squarefree n → n = 4 → a n ≠ 0
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ Squarefree n → n ≠ 4 → a n ≠ 0
theorem main : H1 → H2 → OMA.R_oeis_a201560_R1.H1 := by
  intro h1 h2 n hn hns
  by_cases h : n = 4
  · exact h1 n hn hns h
  · exact h2 n hn hns h
end OMA.R_oeis_a201560_R1_H1_R1
