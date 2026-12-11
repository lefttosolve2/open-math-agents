import OMAReductions.R_oeis_a269657_R1
import Mathlib
namespace OMA.R_oeis_a269657_R1_H2_R1
open OMA.S_oeis_a269657
open PowerSeries
def H1 : Prop := ∀ n : ℕ, 5 < n → n = 6 → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)
def H2 : Prop := ∀ n : ℕ, 5 < n → n ≠ 6 → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)
theorem main : H1 → H2 → OMA.R_oeis_a269657_R1.H2 := by
  intro h1 h2 n h5
  by_cases h : n = 6
  · exact h1 n h5 h
  · exact h2 n h5 h
end OMA.R_oeis_a269657_R1_H2_R1
