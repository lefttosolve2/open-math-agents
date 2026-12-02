import Mathlib

/-!
# a^n > n for integers a ≥ 2

The question asks for a non-analytic proof that `a^n > n`.
Formalized here for natural numbers `a ≥ 2` and `n`.

Source: https://math.stackexchange.com/questions/1401514
-/

namespace OMA.S_mse_1401514

theorem main : ∀ a n : ℕ, 2 ≤ a → n < a ^ n := by
  sorry

end OMA.S_mse_1401514
