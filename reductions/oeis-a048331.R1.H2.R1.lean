import OMAReductions.R_oeis_a048331_R1
import Mathlib
namespace OMA.R_oeis_a048331_R1_H2_R1
open OMA.S_oeis_a048331
def H1 : Prop := ∀ n : ℕ, 10 ≤ n → n = 10 → (a n : ℤ) = 7 * a (n - 5) - 6 * a (n - 10)
def H2 : Prop := ∀ n : ℕ, 10 ≤ n → n ≠ 10 → (a n : ℤ) = 7 * a (n - 5) - 6 * a (n - 10)
theorem main : H1 → H2 → OMA.R_oeis_a048331_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 10
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a048331_R1_H2_R1
