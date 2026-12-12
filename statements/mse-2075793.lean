import Mathlib

/-!
# 3 + a^2/b^2 + b^2/a^2 ≥ 2(a/b + b/a)

The question asks for a proof that `3 + a^2/b^2 + b^2/a^2 ≥ 2(a/b + b/a)` for nonzero reals.
Formalized here: the inequality for real `a, b ≠ 0`.

Source: https://math.stackexchange.com/questions/2075793
-/

namespace OMA.S_mse_2075793

theorem main : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → 2 * (a / b + b / a) ≤ 3 + a ^ 2 / b ^ 2 + b ^ 2 / a ^ 2 := by
  sorry

end OMA.S_mse_2075793
