import Mathlib

/-!
# Every power of 2 is a sum of two squares

The question asks to show that every number of the form `2^n` (`n ∈ ℕ`) is a sum of two squares.
Formalized here with squares of natural numbers.

Source: https://math.stackexchange.com/questions/100506
-/

namespace OMA.S_mse_100506

theorem main : ∀ n : ℕ, ∃ a b : ℕ, 2 ^ n = a ^ 2 + b ^ 2 := by
  sorry

end OMA.S_mse_100506
