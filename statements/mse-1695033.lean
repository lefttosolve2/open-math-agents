import Mathlib

/-!
# 3^n ≥ 3n

The question asks: to prove `3^n ≥ 3n` by induction.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1695033
-/

namespace OMA.S_mse_1695033

theorem main : ∀ n : ℕ, 3 * n ≤ 3 ^ n := by
  sorry

end OMA.S_mse_1695033
