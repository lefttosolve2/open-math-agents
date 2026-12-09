import Mathlib

/-!
# ‖x + y‖ = ‖x‖ + ‖y‖ implies ‖ax + by‖ = ‖ax‖ + ‖by‖ for a, b ≥ 0

The question: in a normed space `ℝᵖ`, if `‖x + y‖ = ‖x‖ + ‖y‖`, show `‖αx + βy‖ = ‖αx‖ + ‖βy‖` for all `α, β ≥ 0`, for a general norm. Stated for any real normed space. The triangle inequality gives `≤`. For `β ≤ α`, `α(x + y) = (αx + βy) + (α − β)y`, so `α‖x‖ + α‖y‖ ≤ ‖αx + βy‖ + (α − β)‖y‖`; the case `α ≤ β` is symmetric.

Source: https://math.stackexchange.com/questions/2721648
-/

namespace OMA.S_mse_2721648

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E), ‖x + y‖ = ‖x‖ + ‖y‖ → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ‖a • x + b • y‖ = ‖a • x‖ + ‖b • y‖ := by
  sorry

end OMA.S_mse_2721648
