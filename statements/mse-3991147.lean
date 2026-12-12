import Mathlib

/-!
# The inverse of f(x) = e^x + x^3 + x - 3 at -2

The question asks for `f^-1(-2)` where `f(x) = e^x + x^3 + x - 3` is invertible (answer `0`).
Formalized here: the only real `x` with `f(x) = -2` is `x = 0`.

Source: https://math.stackexchange.com/questions/3991147
-/

namespace OMA.S_mse_3991147

theorem main : ∀ x : ℝ, Real.exp x + x ^ 3 + x - 3 = -2 → x = 0 := by
  sorry

end OMA.S_mse_3991147
