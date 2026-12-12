import OMAReductions.R_oeis_a250882_R1
import Mathlib
namespace OMA.R_oeis_a250882_R1_H2_R1
open OMA.S_oeis_a250882
open PowerSeries
def H1 : Prop := ∀ n : ℕ, 4 < n → n = 5 → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)
def H2 : Prop := ∀ n : ℕ, 4 < n → n ≠ 5 → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)
theorem main : H1 → H2 → OMA.R_oeis_a250882_R1.H2 := by
  intro h1 h2 n h4
  by_cases h : n = 5
  · exact h1 n h4 h
  · exact h2 n h4 h
end OMA.R_oeis_a250882_R1_H2_R1
