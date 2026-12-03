import Mathlib

/-!
# (b+c)/a² + (c+a)/b² + (a+b)/c² ≥ 1/a + 1/b + 1/c

The question asks for a proof that `(b+c)/a² + (c+a)/b² + (a+b)/c² ≥ 1/a + 1/b + 1/c`.
Formalized here: for positive reals `a, b, c`.

Source: https://math.stackexchange.com/questions/161318
-/

namespace OMA.S_mse_161318

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 1 / a + 1 / b + 1 / c ≤ (b + c) / a ^ 2 + (c + a) / b ^ 2 + (a + b) / c ^ 2 := by
  sorry

end OMA.S_mse_161318
