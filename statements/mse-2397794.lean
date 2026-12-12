import Mathlib

/-!
# ABA = 0 with B invertible does not imply A² = 0

The question: for real `n × n` matrices `A, B`, prove or disprove that `ABA = 0` with `B` invertible implies `A² = 0`. It is false: for `n = 2`, `A = [[1, 0], [0, 0]]` and `B = [[0, 1], [1, 0]]` give `ABA = 0` but `A² = A ≠ 0`.

Source: https://math.stackexchange.com/questions/2397794
-/

namespace OMA.S_mse_2397794

theorem main : ¬ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsUnit B → A * B * A = 0 → A ^ 2 = 0 := by
  sorry

end OMA.S_mse_2397794
