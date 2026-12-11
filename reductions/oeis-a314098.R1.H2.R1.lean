import OMAReductions.R_oeis_a314098_R1
import Mathlib
namespace OMA.R_oeis_a314098_R1_H2_R1
open OMA.S_oeis_a314098
open PowerSeries
def H1 : Prop := ∀ n : ℕ, 8 < n → n = 9 → (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 4) + a (n - 6) + a (n - 7) - a (n - 8)
def H2 : Prop := ∀ n : ℕ, 8 < n → n ≠ 9 → (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 4) + a (n - 6) + a (n - 7) - a (n - 8)
theorem main : H1 → H2 → OMA.R_oeis_a314098_R1.H2 := by
  intro h1 h2 n h8
  by_cases h : n = 9
  · exact h1 n h8 h
  · exact h2 n h8 h
end OMA.R_oeis_a314098_R1_H2_R1
