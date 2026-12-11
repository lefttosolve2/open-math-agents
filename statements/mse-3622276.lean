import Mathlib

/-!
# (a-1)! + 1 < a^(a-1) for natural a > 2

The question asks to prove `(a-1)! + 1 < a^{a-1}` for all natural numbers `a > 2`.

Source: https://math.stackexchange.com/questions/3622276
-/

namespace OMA.S_mse_3622276

theorem main : ∀ a : ℕ, 2 < a → (a - 1).factorial + 1 < a ^ (a - 1) := by
  sorry

end OMA.S_mse_3622276
