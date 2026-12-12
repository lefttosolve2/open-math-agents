import Mathlib

/-!
# If (A + I)^4 = 0 then A is non-singular

The question asks: if `A` is an `n × n` real matrix with `(A + I)^4 = 0`, prove that `A` is non-singular.
Formalized here as `IsUnit A` for `A : Matrix (Fin n) (Fin n) ℝ`.

Source: https://math.stackexchange.com/questions/784076
-/

namespace OMA.S_mse_784076

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (A + 1) ^ 4 = 0 → IsUnit A := by
  sorry

end OMA.S_mse_784076
