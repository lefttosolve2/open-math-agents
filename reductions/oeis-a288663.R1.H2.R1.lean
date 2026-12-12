import OMAReductions.R_oeis_a288663_R1
import Mathlib
namespace OMA.R_oeis_a288663_R1_H2_R1
open OMA.S_oeis_a288663
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n = 7 → (a n : ℚ) = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6)
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → n ≠ 7 → (a n : ℚ) = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6)
theorem main : H1 → H2 → OMA.R_oeis_a288663_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 7
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a288663_R1_H2_R1
