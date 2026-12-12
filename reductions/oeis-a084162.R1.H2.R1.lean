import OMAReductions.R_oeis_a084162_R1
import Mathlib
namespace OMA.R_oeis_a084162_R1_H2_R1

open OMA.S_oeis_a084162
def H1 : Prop := ∀ n : ℕ, a n < 2 * Nat.log 3 (endPrime n) ^ 2
def H2 : Prop := ∀ n : ℕ, 2 < n → a n < 2 * n ^ 2
theorem main : H1 → H2 → OMA.R_oeis_a084162_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a084162_R1_H2_R1
