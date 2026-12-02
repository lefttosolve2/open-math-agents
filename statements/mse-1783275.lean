import Mathlib

/-!
# A monic quadratic bounded by 8 in absolute value on [1, 9]

The question asks for the monic quadratic `f` with `|f(x)| ≤ 8` for all `x ∈ [1, 9]`.
Formalized here: if `x^2 + bx + c` is bounded by `8` in absolute value on `[1, 9]`, then `b = -10` and `c = 17` (so `f(x) = (x-5)^2 - 8`).

Source: https://math.stackexchange.com/questions/1783275
-/

namespace OMA.S_mse_1783275

theorem main : ∀ b c : ℝ, (∀ x : ℝ, 1 ≤ x → x ≤ 9 → |x ^ 2 + b * x + c| ≤ 8) → b = -10 ∧ c = 17 := by
  sorry

end OMA.S_mse_1783275
