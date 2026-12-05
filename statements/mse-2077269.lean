import Mathlib

/-!
# √1000 < (2/1)(4/3)(6/5)⋯(1000/999) < 1000

The question: `x = (2/1)·(4/3)·(6/5)·(8/7)⋯(998/997)·(1000/999)`; prove that `√1000 < x < 1000`. The product is written as `Π_{k=0}^{499} (2k + 2)/(2k + 1)`.

Source: https://math.stackexchange.com/questions/2077269
-/

namespace OMA.S_mse_2077269

theorem main : Real.sqrt 1000 < ∏ k ∈ Finset.range 500, ((2 * k + 2 : ℝ) / (2 * k + 1)) ∧ ∏ k ∈ Finset.range 500, ((2 * k + 2 : ℝ) / (2 * k + 1)) < 1000 := by
  sorry

end OMA.S_mse_2077269
