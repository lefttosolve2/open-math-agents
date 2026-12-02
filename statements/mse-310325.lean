import Mathlib

/-!
# Is the Euclidean norm differentiable at 0?

The question asks whether the Euclidean norm is differentiable at `0`.
Formalized here: on any nontrivial real normed space `E`, the norm is not differentiable at `0`.

Source: https://math.stackexchange.com/questions/310325
-/

namespace OMA.S_mse_310325

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E], ¬ DifferentiableAt ℝ (fun x : E => ‖x‖) (0 : E) := by
  sorry

end OMA.S_mse_310325
