import Mathlib

/-!
# (a+1/b)² + (b+1/c)² + (c+1/a)² ≥ 16 when ab + bc + ca = 1

The question: for positive reals `a, b, c` with `ab + bc + ca = 1`, prove `(a + 1/b)² + (b + 1/c)² + (c + 1/a)² ≥ 16`.

Source: https://math.stackexchange.com/questions/188790
-/

namespace OMA.S_mse_188790

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b + b * c + c * a = 1 → 16 ≤ (a + 1 / b) ^ 2 + (b + 1 / c) ^ 2 + (c + 1 / a) ^ 2 := by
  sorry

end OMA.S_mse_188790
