import Mathlib

/-!
# A function g with g(ln(x + sqrt(x^2+1))) = x

The question asks for a function `g` with `g(f(x)) = x` where `f(x) = ln(x + sqrt(x^2+1))`.
Formalized here: there is a real function `g` with `g (Real.log (x + √(x^2+1))) = x` for all real `x` (namely `sinh`).

Source: https://math.stackexchange.com/questions/2400323
-/

namespace OMA.S_mse_2400323

theorem main : ∃ g : ℝ → ℝ, ∀ x : ℝ, g (Real.log (x + Real.sqrt (x ^ 2 + 1))) = x := by
  sorry

end OMA.S_mse_2400323
