import Mathlib

/-!
# The number of compositions of n is 2^(n-1)

The question asks to prove that a positive integer `n` can be written as an ordered sum in `2^(n-1)` ways.
Formalized here: `Fintype.card (Composition n) = 2 ^ (n - 1)` for `n > 0`.

Source: https://math.stackexchange.com/questions/1658537
-/

namespace OMA.S_mse_1658537

theorem main : ∀ n : ℕ, 0 < n → Fintype.card (Composition n) = 2 ^ (n - 1) := by
  sorry

end OMA.S_mse_1658537
