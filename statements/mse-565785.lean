import Mathlib

/-!
# |z| > |c| + 1 ⟹ |z² + c| > |z|

The question asks: for `f(z) = z² + c`, if `|z| > |c| + 1`, show that `|f(z)| > |z|`.
Formalized here for complex `z`, `c`.

Source: https://math.stackexchange.com/questions/565785
-/

namespace OMA.S_mse_565785

theorem main : ∀ z c : ℂ, ‖z‖ > ‖c‖ + 1 → ‖z ^ 2 + c‖ > ‖z‖ := by
  sorry

end OMA.S_mse_565785
