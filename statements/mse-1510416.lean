import Mathlib

/-!
# (a + 1/a)² + (b + 1/b)² ≥ 25/2 when a + b = 1

The question asks for a proof that `(a + 1/a)² + (b + 1/b)² ≥ 25/2` for positive reals with `a + b = 1`.
Formalized here: for positive reals `a, b` with `a + b = 1`, that inequality.

Source: https://math.stackexchange.com/questions/1510416
-/

namespace OMA.S_mse_1510416

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → 25 / 2 ≤ (a + 1 / a) ^ 2 + (b + 1 / b) ^ 2 := by
  sorry

end OMA.S_mse_1510416
