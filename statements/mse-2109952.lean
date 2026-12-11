import Mathlib

/-!
# For a real matrix A, N(A) ∩ Im(Aᵀ) = {0}

The question: let `A` be an `m × n` real matrix; show `N(A) ∩ Im(Aᵀ) = {0}`. If `Ax = 0` and `x = Aᵀy`, then `x · x = (Aᵀy) · x = y · (Ax) = 0`, so `x = 0`.

Source: https://math.stackexchange.com/questions/2109952
-/

namespace OMA.S_mse_2109952

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ), A.mulVec x = 0 → x = A.transpose.mulVec y → x = 0 := by
  sorry

end OMA.S_mse_2109952
