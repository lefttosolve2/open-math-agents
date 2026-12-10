import Mathlib

/-!
# (AB)^T = B^T A^T

The question asks how to prove that `(AB)^T = B^T A^T`.
Formalized here: for real `n × n` matrices `A B`, `(A * B)ᵀ = Bᵀ * Aᵀ`.

Source: https://math.stackexchange.com/questions/2920688
-/

namespace OMA.S_mse_2920688

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), (A * B).transpose = B.transpose * A.transpose := by
  sorry

end OMA.S_mse_2920688
