import Mathlib

/-!
# A bounded linear map with ‖Tx‖ ≥ b‖x‖, b > 0, is one-to-one

The question: let `T` be a bounded linear transformation from a normed space `X` onto a normed space `Y`. If `‖Tx‖ ≥ b‖x‖` for all `x`, with `b > 0`, show that `T` is one-to-one. Formalized over `ℝ`; the onto hypothesis is not needed and is left out, so the statement is stronger. If `Tx = Ty`, then `b‖x − y‖ ≤ ‖T(x − y)‖ = 0`.

Source: https://math.stackexchange.com/questions/2190862
-/

namespace OMA.S_mse_2190862

theorem main : ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (b : ℝ), 0 < b → (∀ x, b * ‖x‖ ≤ ‖T x‖) → Function.Injective T := by
  sorry

end OMA.S_mse_2190862
