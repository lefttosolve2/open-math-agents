import Mathlib

/-!
# (a^2+b^2)(b^2+c^2)(c^2+a^2) >= 8a^2b^2c^2

The question asks to prove `(a^2+b^2)(b^2+c^2)(c^2+a^2) ≥ 8a^2b^2c^2`.
Formalized here for real `a, b, c`.

Source: https://math.stackexchange.com/questions/609888
-/

namespace OMA.S_mse_609888

theorem main : ∀ a b c : ℝ, 8 * a ^ 2 * b ^ 2 * c ^ 2 ≤ (a ^ 2 + b ^ 2) * (b ^ 2 + c ^ 2) * (c ^ 2 + a ^ 2) := by
  sorry

end OMA.S_mse_609888
