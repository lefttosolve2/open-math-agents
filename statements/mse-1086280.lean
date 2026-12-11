import Mathlib

/-!
# x^4 + rx + s = 0 has at most two distinct real roots

The question asks to show that `x^4 + rx + s = 0` has at most two distinct real roots (it also asks for a condition giving exactly two; that part is not formalized).
Formalized here as: three pairwise distinct real roots cannot exist, for any real `r, s`.

Source: https://math.stackexchange.com/questions/1086280
-/

namespace OMA.S_mse_1086280

theorem main : ∀ r s x y z : ℝ, x ^ 4 + r * x + s = 0 → y ^ 4 + r * y + s = 0 → z ^ 4 + r * z + s = 0 → x ≠ y → y ≠ z → x ≠ z → False := by
  sorry

end OMA.S_mse_1086280
