import Mathlib

/-!
# exp x = 3x has a solution in [0, 1]

The question: prove that `exp(x) = 3x` has at least one solution `x ∈ [0, 1]`. The function `f(x) = eˣ − 3x` is continuous with `f(0) = 1 > 0` and `f(1) = e − 3 < 0`, so the intermediate value theorem gives a zero in `[0, 1]`.

Source: https://math.stackexchange.com/questions/425092
-/

namespace OMA.S_mse_425092

theorem main : ∃ x ∈ Set.Icc (0 : ℝ) 1, Real.exp x = 3 * x := by
  sorry

end OMA.S_mse_425092
