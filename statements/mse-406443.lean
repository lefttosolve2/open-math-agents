import Mathlib

/-!
# Reverse triangle inequality for norms

The question asks how to prove `| ‖x‖ - ‖y‖ | ≤ ‖x - y‖`.
Formalized here in a normed group.

Source: https://math.stackexchange.com/questions/406443
-/

namespace OMA.S_mse_406443

theorem main : ∀ (E : Type) [NormedAddCommGroup E] (x y : E), |‖x‖ - ‖y‖| ≤ ‖x - y‖ := by
  sorry

end OMA.S_mse_406443
