import Mathlib

/-!
# (a^n + b^n)/2 ≥ ((a + b)/2)^n for a, b > 0

The question asks to prove by induction that for all `a, b > 0` and `n ∈ ℕ`, `(a^n + b^n)/2 ≥ ((a + b)/2)^n`.

Source: https://math.stackexchange.com/questions/1753380
-/

namespace OMA.S_mse_1753380

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → ∀ n : ℕ, ((a + b) / 2) ^ n ≤ (a ^ n + b ^ n) / 2 := by
  sorry

end OMA.S_mse_1753380
