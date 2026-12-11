import Mathlib

/-!
# sin is not onto the reals

The question asks how to prove that `sin : ℝ → ℝ` is not onto.
Formalized here: `Real.sin` is not surjective.

Source: https://math.stackexchange.com/questions/1136973
-/

namespace OMA.S_mse_1136973

theorem main : ¬ Function.Surjective Real.sin := by
  sorry

end OMA.S_mse_1136973
