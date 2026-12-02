import Mathlib

/-!
# No real square matrix satisfies AᵀA = -I

The question asks for an example of an `n × n` matrix with `AᵀA = -I`; over the reals there is none, since the diagonal of `AᵀA` is a sum of squares.
Formalized here: for `n > 0` there is no real `n × n` matrix `A` with `Aᵀ * A = -1`.

Source: https://math.stackexchange.com/questions/1410653
-/

namespace OMA.S_mse_1410653

theorem main : ∀ n : ℕ, 0 < n → ¬ ∃ A : Matrix (Fin n) (Fin n) ℝ, Matrix.transpose A * A = -1 := by
  sorry

end OMA.S_mse_1410653
