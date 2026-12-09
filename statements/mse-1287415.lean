import Mathlib

/-!
# A real square matrix with M² + Mᵀ = I is invertible

The question: if `M` is an `n × n` real matrix with `M² + Mᵀ = Iₙ`, prove that `M` is invertible. Stated with `IsUnit M`. If `Mv = 0`, then applying the identity to `v` gives `Mᵀv = v`, so `v·v = v·(Mᵀv) = (Mv)·v = 0`, and `v = 0`.

Source: https://math.stackexchange.com/questions/1287415
-/

namespace OMA.S_mse_1287415

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M * M + M.transpose = 1 → IsUnit M := by
  sorry

end OMA.S_mse_1287415
