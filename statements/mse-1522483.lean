import Mathlib

/-!
# If a, b, c > 0, every root of ax² + bx + c has negative real part

The question: for `ax² + bx + c = 0` with `a, b, c > 0`, show that the (complex) solutions have negative real part. With `z = x + iy`: the imaginary part gives `y(2ax + b) = 0`; if `x ≥ 0` then `2ax + b > 0`, so `y = 0` and the real part gives `ax² + bx + c = 0`, impossible for `x ≥ 0`.

Source: https://math.stackexchange.com/questions/1522483
-/

namespace OMA.S_mse_1522483

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ∀ z : ℂ, (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → z.re < 0 := by
  sorry

end OMA.S_mse_1522483
