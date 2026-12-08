import Mathlib

/-!
# sin and cos are linearly independent functions ℝ → ℝ

The question: in the real vector space of functions `ℝ → ℝ`, prove that `sin` and `cos` are linearly independent. If `a sin + b cos = 0`, evaluating at `0` gives `b = 0` and at `π/2` gives `a = 0`.

Source: https://math.stackexchange.com/questions/269668
-/

namespace OMA.S_mse_269668

theorem main : LinearIndependent ℝ ![Real.sin, Real.cos] := by
  sorry

end OMA.S_mse_269668
