import Mathlib

/-!
# If every row of a square matrix sums to zero, it is singular

The question: prove that if each row of a (square) matrix sums to zero then it has no inverse. Stated for real `n × n` matrices with `n > 0`, concluding `det A = 0`. `A` sends the all-ones vector, which is nonzero, to `0`.

Source: https://math.stackexchange.com/questions/1524109
-/

namespace OMA.S_mse_1524109

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 0 < n → (∀ i, ∑ j, A i j = 0) → A.det = 0 := by
  sorry

end OMA.S_mse_1524109
