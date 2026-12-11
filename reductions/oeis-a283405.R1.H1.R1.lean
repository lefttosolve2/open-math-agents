import OMAReductions.R_oeis_a283405_R1
import Mathlib
namespace OMA.R_oeis_a283405_R1_H1_R1
open OMA.S_oeis_a283405
def H1 : Prop := ∀ n : ℕ, 34 ≤ n → n = 34 → (a n : ℚ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)
def H2 : Prop := ∀ n : ℕ, 34 ≤ n → n ≠ 34 → (a n : ℚ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)
theorem main : H1 → H2 → OMA.R_oeis_a283405_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 34
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a283405_R1_H1_R1
