import Mathlib

/-!
# A Hermitian unitary matrix is I − 2P for an orthogonal projection P

The question: if `Q ∈ ℂ^{m×m}` is both Hermitian and unitary, prove that `Q = I − 2P` for some orthogonal projector `P` (`P = P*`, `P² = P`). Take `P = (I − Q)/2`; `Q² = Q*Q = I` gives `P² = P`.

Source: https://math.stackexchange.com/questions/2903309
-/

namespace OMA.S_mse_2903309

theorem main : ∀ (m : ℕ) (Q : Matrix (Fin m) (Fin m) ℂ), Q.IsHermitian → Q.conjTranspose * Q = 1 → Q * Q.conjTranspose = 1 → ∃ P : Matrix (Fin m) (Fin m) ℂ, P.IsHermitian ∧ P * P = P ∧ Q = 1 - (2 : ℝ) • P := by
  sorry

end OMA.S_mse_2903309
