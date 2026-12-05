import Mathlib

/-!
# If A has linearly dependent columns, then AᵀA is singular

The question: prove that if `A` has linearly dependent columns, then `AᵀA` is singular. Stated for a real `m × n` matrix, dependent columns as `Av = 0` for some `v ≠ 0`, singular as `det = 0`. Then `AᵀAv = Aᵀ0 = 0` with `v ≠ 0`.

Source: https://math.stackexchange.com/questions/994062
-/

namespace OMA.S_mse_994062

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), (∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = 0) → (A.transpose * A).det = 0 := by
  sorry

end OMA.S_mse_994062
