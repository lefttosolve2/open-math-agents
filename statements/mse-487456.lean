import Mathlib

/-!
# (1/a - 1)(1/b - 1)(1/c - 1) ≥ 8 when a + b + c = 1

The question asks for a proof that for positive reals with `a + b + c = 1`, `(1/a - 1)(1/b - 1)(1/c - 1) ≥ 8`.
Formalized here: the inequality over positive reals `a, b, c` with `a + b + c = 1`.

Source: https://math.stackexchange.com/questions/487456
-/

namespace OMA.S_mse_487456

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 → 8 ≤ (1 / a - 1) * (1 / b - 1) * (1 / c - 1) := by
  sorry

end OMA.S_mse_487456
