import Mathlib

/-!
# If AAᵀB = AAᵀC for real matrices, then AᵀB = AᵀC

The question: for matrices with `AAᵀB = AAᵀC`, where `A` is `m × n`, show `AᵀB = AᵀC`. Stated for real matrices, with `B, C` of size `m × p`. With `M = Aᵀ(B − C)`, `MᵀM = (B − C)ᵀAAᵀ(B − C) = 0`, and over `ℝ` this forces `M = 0`.

Source: https://math.stackexchange.com/questions/2418534
-/

namespace OMA.S_mse_2418534

theorem main : ∀ (m n p : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (B C : Matrix (Fin m) (Fin p) ℝ), A * A.transpose * B = A * A.transpose * C → A.transpose * B = A.transpose * C := by
  sorry

end OMA.S_mse_2418534
