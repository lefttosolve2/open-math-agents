import Mathlib

/-!
# The number of compositions of n is 2^(n-1)

The question asks for an induction proof that the number of compositions of a positive integer `n` is `2^(n-1)`.
Formalized here: `Fintype.card (Composition n) = 2 ^ (n - 1)` for `n > 0`.

Source: https://math.stackexchange.com/questions/3163924
-/

namespace OMA.S_mse_3163924

theorem main : ∀ n : ℕ, 0 < n → Fintype.card (Composition n) = 2 ^ (n - 1) := by
  sorry

end OMA.S_mse_3163924
