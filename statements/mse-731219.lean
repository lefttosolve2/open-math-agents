import Mathlib

/-!
# A'A is singular when A is n × m with n < m

The question asks to show that `A'A` is singular (non-invertible) if `A` is an `n × m` matrix with `n < m`.
Formalized here for real matrices, singular meaning `det (Aᵀ A) = 0`.

Source: https://math.stackexchange.com/questions/731219
-/

namespace OMA.S_mse_731219

theorem main : ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ), n < m → (A.transpose * A).det = 0 := by
  sorry

end OMA.S_mse_731219
