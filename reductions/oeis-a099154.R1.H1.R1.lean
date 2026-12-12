import OMAReductions.R_oeis_a099154_R1
import Mathlib
namespace OMA.R_oeis_a099154_R1_H1_R1
open OMA.S_oeis_a099154
def H1 : Prop := ∀ k : ℕ, 122 < k → k = 123 → 1 ≤ twinPrimesInSquareInterval k
def H2 : Prop := ∀ k : ℕ, 122 < k → k ≠ 123 → 1 ≤ twinPrimesInSquareInterval k
theorem main : H1 → H2 → OMA.R_oeis_a099154_R1.H1 := by
  intro h1 h2 k hk
  by_cases h : k = 123
  · exact h1 k hk h
  · exact h2 k hk h
end OMA.R_oeis_a099154_R1_H1_R1
