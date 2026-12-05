import Mathlib

/-!
# a² + b² + c² + d² = 4 implies (a + 2)(b + 2) ≥ cd

The question asks to prove `(a + 2)(b + 2) ≥ cd` for real numbers `a, b, c, d` with `a² + b² + c² + d² = 4`.

Source: https://math.stackexchange.com/questions/3830865
-/

namespace OMA.S_mse_3830865

theorem main : ∀ a b c d : ℝ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 → (a + 2) * (b + 2) ≥ c * d := by
  sorry

end OMA.S_mse_3830865
