import Mathlib

/-!
# A skew-symmetric invertible n × n matrix has n even

The question: if the `n × n` matrix `M` is skew-symmetric and invertible, prove that `n` is even. Real entries. `det M = det Mᵀ = det(−M) = (−1)ⁿ det M`, and `det M ≠ 0`, so `(−1)ⁿ = 1`.

Source: https://math.stackexchange.com/questions/3240133
-/

namespace OMA.S_mse_3240133

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M.transpose = -M → IsUnit M → Even n := by
  sorry

end OMA.S_mse_3240133
