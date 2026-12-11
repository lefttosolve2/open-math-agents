import OMAReductions.R_oeis_a219699_R1
import Mathlib
namespace OMA.R_oeis_a219699_R1_H2_R1
open OMA.S_oeis_a219699
open PowerSeries Finset
def H1 : Prop := ∀ n : ℕ, 6 < n → n = 7 → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)
def H2 : Prop := ∀ n : ℕ, 6 < n → n ≠ 7 → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)
theorem main : H1 → H2 → OMA.R_oeis_a219699_R1.H2 := by
  intro h1 h2 n h6
  by_cases h : n = 7
  · exact h1 n h6 h
  · exact h2 n h6 h
end OMA.R_oeis_a219699_R1_H2_R1
