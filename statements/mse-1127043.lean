import Mathlib

/-!
# f(x) = x² + 12x + 30: f(f(f(f(f(x))))) = 0 exactly for x = −6 ± 6^(1/32)

The question: for `f(x) = x² + 12x + 30`, solve `f(f(f(f(f(x))))) = 0` (the asker got `x = −6` and asks whether that is right). Stated over the reals: the solutions are exactly `x = −6 + 6^(1/32)` and `x = −6 − 6^(1/32)`. Since `f(x) = (x + 6)² − 6`, the `n`-th iterate is `(x + 6)^(2ⁿ) − 6`, so the equation is `(x + 6)³² = 6`.

Source: https://math.stackexchange.com/questions/1127043
-/

namespace OMA.S_mse_1127043

theorem main : ∀ x : ℝ, (fun y : ℝ => y ^ 2 + 12 * y + 30)^[5] x = 0 ↔ x = -6 + (6 : ℝ) ^ ((1 : ℝ) / 32) ∨ x = -6 - (6 : ℝ) ^ ((1 : ℝ) / 32) := by
  sorry

end OMA.S_mse_1127043
