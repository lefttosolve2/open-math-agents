import Mathlib

/-!
# (a/b + b/c + c/a)² ≥ (a + b + c)(1/a + 1/b + 1/c)

The question: let `a, b, c` be positive reals. Prove that `(a/b + b/c + c/a)² ≥ (a + b + c)(1/a + 1/b + 1/c)`.

Source: https://math.stackexchange.com/questions/1107545
-/

namespace OMA.S_mse_1107545

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (a / b + b / c + c / a) ^ 2 ≥ (a + b + c) * (1 / a + 1 / b + 1 / c) := by
  sorry

end OMA.S_mse_1107545
