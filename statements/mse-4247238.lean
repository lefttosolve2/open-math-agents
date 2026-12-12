import Mathlib

/-!
# All c with 2e^(2x) - (c+1)e^x + 2 >= 0 for every real x

The question asks for the interval of `c` such that `2e^{2x} - (c+1)eˣ + 2 ≥ 0` for all real `x`.
Formalized here: the set of such `c` is `(-∞, 3]`.

Source: https://math.stackexchange.com/questions/4247238
-/

namespace OMA.S_mse_4247238

theorem main : {c : ℝ | ∀ x : ℝ, 0 ≤ 2 * Real.exp (2 * x) - (c + 1) * Real.exp x + 2} = Set.Iic 3 := by
  sorry

end OMA.S_mse_4247238
