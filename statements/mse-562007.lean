import Mathlib

/-!
# A nonzero 2×2 matrix with A^2 + A = 0 need not be invertible

The question asks to prove or disprove: if `A` is a nonzero `2 × 2` matrix with `A^2 + A = 0`, then `A` is invertible.
Formalized here as the negation over the reals (it fails for `A = diag(-1, 0)`).

Source: https://math.stackexchange.com/questions/562007
-/

namespace OMA.S_mse_562007

theorem main : ¬ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A ≠ 0 → A ^ 2 + A = 0 → IsUnit A := by
  sorry

end OMA.S_mse_562007
