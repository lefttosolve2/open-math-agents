import Mathlib

/-!
# An injective function with f'(x) = 0 at some point

The question asks for an example of an injective function `f : ℝ → ℝ` with `f'(x) = 0` for some `x`.
Formalized here: `f(x) = x^3` is injective and `deriv f 0 = 0`.

Source: https://math.stackexchange.com/questions/2254084
-/

namespace OMA.S_mse_2254084

theorem main : ∃ f : ℝ → ℝ, Function.Injective f ∧ ∃ x : ℝ, deriv f x = 0 := by
  sorry

end OMA.S_mse_2254084
