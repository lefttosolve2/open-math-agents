import Mathlib

/-!
# x^2 + 2x + 1 on the complex numbers is not a bijection

The question asks whether `f : ℂ → ℂ`, `f(x) = x^2 + 2x + 1` is a bijection.
Formalized here: `fun x : ℂ => x ^ 2 + 2 * x + 1` is not bijective.

Source: https://math.stackexchange.com/questions/4419077
-/

namespace OMA.S_mse_4419077

theorem main : ¬ Function.Bijective (fun x : ℂ => x ^ 2 + 2 * x + 1) := by
  sorry

end OMA.S_mse_4419077
