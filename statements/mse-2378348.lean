import Mathlib

/-!
# If B²x = 0 for some x ≠ 0, then B is not invertible

The question: if `B` is a real `n × n` matrix and `B²x = 0` for some vector `x ≠ 0`, then `B` is not invertible. `det(B²) = 0`, so `(det B)² = 0` and `det B = 0`.

Source: https://math.stackexchange.com/questions/2378348
-/

namespace OMA.S_mse_2378348

theorem main : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ), (B ^ 2).mulVec x = 0 → x ≠ 0 → ¬ IsUnit B := by
  sorry

end OMA.S_mse_2378348
