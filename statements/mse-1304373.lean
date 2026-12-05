import Mathlib

/-!
# If A² = I then det A = ±1

The question asks whether `A² = I` implies `|A| = ±1` for a square matrix.
Formalized here: for a real `n × n` matrix `A` with `A ^ 2 = 1`, `det A = 1 ∨ det A = -1`.

Source: https://math.stackexchange.com/questions/1304373
-/

namespace OMA.S_mse_1304373

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A ^ 2 = 1 → A.det = 1 ∨ A.det = -1 := by
  sorry

end OMA.S_mse_1304373
