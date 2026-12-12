import Mathlib

/-!
# Limit of x(n+1) = x(n)/2 + 2 with x(1) = 8

The question asks to show that `x(1) = 8`, `x(n+1) = x(n)/2 + 2` is bounded and monotone and to find its limit.
Formalized here: with the first term indexed at `0`, the sequence tends to `4`.

Source: https://math.stackexchange.com/questions/835259
-/

namespace OMA.S_mse_835259

theorem main : ∀ x : ℕ → ℝ, x 0 = 8 → (∀ n, x (n + 1) = x n / 2 + 2) → Filter.Tendsto x Filter.atTop (nhds 4) := by
  sorry

end OMA.S_mse_835259
