import Mathlib

/-!
# An integer n ≡ 3 (mod 4) is not a sum of two squares

The question asks: let `n` be a positive integer with `n ≡ 3 (mod 4)`; show that `n` cannot be written as the sum of two squares.
Formalized here for every integer `n ≡ 3 (mod 4)` and squares of integers.

Source: https://math.stackexchange.com/questions/2749025
-/

namespace OMA.S_mse_2749025

theorem main : ∀ n : ℤ, n % 4 = 3 → ¬ ∃ x y : ℤ, n = x ^ 2 + y ^ 2 := by
  sorry

end OMA.S_mse_2749025
