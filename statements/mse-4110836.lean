import Mathlib

/-!
# If a⁴ + b⁴ + c⁴ + d⁴ = 4abcd for positive reals then a = b = c = d

The question asks: if `a`, `b`, `c`, `d` are positive real numbers with `a⁴ + b⁴ + c⁴ + d⁴ = 4abcd`, prove that `a = b = c = d`.

Source: https://math.stackexchange.com/questions/4110836
-/

namespace OMA.S_mse_4110836

theorem main : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 = 4 * a * b * c * d → a = b ∧ b = c ∧ c = d := by
  sorry

end OMA.S_mse_4110836
