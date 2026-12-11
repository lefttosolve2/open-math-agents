import Mathlib

/-!
# If A² = 0, then 0 is the only eigenvalue of A

The question: show that if `A²` is the zero matrix, the only eigenvalue of `A` is `0`. Stated for real `n × n` matrices: if `Av = cv` with `v ≠ 0`, then `0 = A²v = c²v`, so `c = 0`.

Source: https://math.stackexchange.com/questions/2032482
-/

namespace OMA.S_mse_2032482

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A * A = 0 → ∀ (c : ℝ) (v : Fin n → ℝ), v ≠ 0 → Matrix.mulVec A v = c • v → c = 0 := by
  sorry

end OMA.S_mse_2032482
