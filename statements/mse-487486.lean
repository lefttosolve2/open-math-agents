import Mathlib

/-!
# (a + 1/a)^2 + (b + 1/b)^2 ≥ 25/2 when a + b = 1

The question asks for a proof that for positive reals with `a + b = 1`, `(a + 1/a)^2 + (b + 1/b)^2 ≥ 25/2`.
Formalized here: the inequality for positive real `a, b` with `a + b = 1`.

Source: https://math.stackexchange.com/questions/487486
-/

namespace OMA.S_mse_487486

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → 25 / 2 ≤ (a + 1 / a) ^ 2 + (b + 1 / b) ^ 2 := by
  sorry

end OMA.S_mse_487486
