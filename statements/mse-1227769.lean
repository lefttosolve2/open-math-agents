import Mathlib

/-!
# The infinite nested cube root cbrt(a cbrt(a ...)) equals sqrt(a)

The question asks whether `∛(a ∛(a ∛(a ...))) = √a`. A positive fixed point `x` of the nesting satisfies `x³ = a x`.
Formalized here: for `a > 0` and `x > 0` with `x^3 = a x`, `x = √a`.

Source: https://math.stackexchange.com/questions/1227769
-/

namespace OMA.S_mse_1227769

theorem main : ∀ a x : ℝ, 0 < a → 0 < x → x ^ 3 = a * x → x = Real.sqrt a := by
  sorry

end OMA.S_mse_1227769
