import Mathlib

/-!
# Ordered pairs of positive integers with x + 2y = 100

The question asks for the number of ordered pairs of positive integers `(x, y)` with `x + 2y = 100`.
Formalized here: among pairs with `1 ≤ x, y ≤ 100`, exactly `49` satisfy `x + 2 * y = 100`.

Source: https://math.stackexchange.com/questions/2663584
-/

namespace OMA.S_mse_2663584

theorem main : ((Finset.Icc 1 100 ×ˢ Finset.Icc 1 100).filter (fun p : ℕ × ℕ => p.1 + 2 * p.2 = 100)).card = 49 := by
  sorry

end OMA.S_mse_2663584
