import Mathlib

/-!
# If Av = λv and I − A is invertible, then (I − A)⁻¹v = v/(1 − λ)

The question: Strang says that if `A` has eigenvector `v` with eigenvalue `λ`, then `(I − A)⁻¹` has the same eigenvector with eigenvalue `1/(1 − λ)`; why? Stated for real `n × n` matrices: if `Av = λv` and `I − A` is invertible, then `(I − A)⁻¹v = (1/(1 − λ))v`. Here `(I − A)v = (1 − λ)v`; when `λ = 1` this forces `v = 0` and both sides vanish.

Source: https://math.stackexchange.com/questions/237871
-/

namespace OMA.S_mse_237871

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (l : ℝ), Matrix.mulVec A v = l • v → IsUnit (1 - A).det → Matrix.mulVec (1 - A)⁻¹ v = (1 / (1 - l)) • v := by
  sorry

end OMA.S_mse_237871
