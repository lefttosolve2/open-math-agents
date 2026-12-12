import Mathlib

/-!
# e^x is continuous on (0, ∞)

The question asks for a proof that `e^x` is continuous on `(0, ∞)`.
Formalized here: `Real.exp` is continuous on `Set.Ioi 0`.

Source: https://math.stackexchange.com/questions/1207037
-/

namespace OMA.S_mse_1207037

theorem main : ContinuousOn Real.exp (Set.Ioi (0 : ℝ)) := by
  sorry

end OMA.S_mse_1207037
