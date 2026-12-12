import Mathlib

/-!
# ax + bx + ay + by ≤ 300

The question asks: let `a, b, x, y` be positive numbers with `ax ≤ 100`, `bx ≤ 100`, `ay ≤ 100`, `by ≤ 50`. Prove that `ax + bx + ay + by ≤ 300`.

Source: https://math.stackexchange.com/questions/763429
-/

namespace OMA.S_mse_763429

theorem main : ∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y → a * x ≤ 100 → b * x ≤ 100 → a * y ≤ 100 → b * y ≤ 50 → a * x + b * x + a * y + b * y ≤ 300 := by
  sorry

end OMA.S_mse_763429
