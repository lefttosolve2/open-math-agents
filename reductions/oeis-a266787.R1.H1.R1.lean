import OMAReductions.R_oeis_a266787_R1
import Mathlib
namespace OMA.R_oeis_a266787_R1_H1_R1
open OMA.S_oeis_a266787
open PowerSeries
def H1 : Prop := ∀ n : ℕ, 10 < n → n = 11 → (a n : ℤ) = 11001 * a (n - 2) - 10011000 * a (n - 4) + 10000000 * a (n - 6)
def H2 : Prop := ∀ n : ℕ, 10 < n → n ≠ 11 → (a n : ℤ) = 11001 * a (n - 2) - 10011000 * a (n - 4) + 10000000 * a (n - 6)
theorem main : H1 → H2 → OMA.R_oeis_a266787_R1.H1 := by
  intro h1 h2 n h10
  by_cases h : n = 11
  · exact h1 n h10 h
  · exact h2 n h10 h
end OMA.R_oeis_a266787_R1_H1_R1
