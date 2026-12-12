import Mathlib

/-!
# ⁿ√(aⁿ − bⁿ) → a for a > b > 0

The question: with `a > b > 0`, find `lim_{n→∞} ⁿ√(aⁿ − bⁿ)`. The limit is `a`; the root is `(aⁿ − bⁿ)^(1/n)` (a real power). For `n ≥ 1`, `aⁿ(1 − b/a) ≤ aⁿ − bⁿ ≤ aⁿ`, so the root lies between `a·(1 − b/a)^(1/n)` and `a`, and `(1 − b/a)^(1/n) → 1`.

Source: https://math.stackexchange.com/questions/28166
-/

namespace OMA.S_mse_28166

theorem main : ∀ a b : ℝ, 0 < b → b < a → Filter.Tendsto (fun n : ℕ => (a ^ n - b ^ n) ^ (1 / (n : ℝ))) Filter.atTop (nhds a) := by
  sorry

end OMA.S_mse_28166
