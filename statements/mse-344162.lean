import Mathlib

/-!
# Normalizing a Cauchy sequence need not give a Cauchy sequence

The question takes a Cauchy sequence `(x_n)` in a normed space and asks whether `x_n / ‖x_n‖` is again Cauchy.
Formalized here as the answer no: a real sequence with nonzero terms that is Cauchy while `x_n / ‖x_n‖` is not.

Source: https://math.stackexchange.com/questions/344162
-/

namespace OMA.S_mse_344162

theorem main : ∃ x : ℕ → ℝ, (∀ n, x n ≠ 0) ∧ CauchySeq x ∧ ¬ CauchySeq (fun n => x n / ‖x n‖) := by
  sorry

end OMA.S_mse_344162
