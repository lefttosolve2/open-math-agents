import Mathlib

/-!
# Least a with 4ax² + 1/x ≥ 1 for all x > 0

The question asks for the least real `a` such that `4ax² + 1/x ≥ 1` for all `x > 0`.
Formalized here: `1/27` is the least element of that set of `a`.

Source: https://math.stackexchange.com/questions/1798274
-/

namespace OMA.S_mse_1798274

theorem main : IsLeast {a : ℝ | ∀ x : ℝ, 0 < x → 1 ≤ 4 * a * x ^ 2 + 1 / x} (1 / 27) := by
  sorry

end OMA.S_mse_1798274
