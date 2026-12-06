import Mathlib

/-!
# If A is a real skew-symmetric matrix, then I − A is nonsingular

The question: if `A` is a real skew-symmetric matrix, prove `I − A` is nonsingular. Formalized for real `n × n` matrices with `Aᵀ = −A`. If `(I − A)v = 0` then `Av = v`, and `v·Av = (Aᵀv)·v = −v·Av` gives `v·v = 0`, so `v = 0`.

Source: https://math.stackexchange.com/questions/2331321
-/

namespace OMA.S_mse_2331321

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A → IsUnit (1 - A) := by
  sorry

end OMA.S_mse_2331321
