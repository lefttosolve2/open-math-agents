import Mathlib

/-!
# (1 + 1/n)^n < n for n at least 3

The question asks for a proof that `(1 + 1/n)^n < n` for `n` greater than `3` (it already holds at `n = 3`).
Formalized here: for every natural number `n ≥ 3`, `(1 + 1/n)^n < n` in the reals.

Source: https://math.stackexchange.com/questions/89583
-/

namespace OMA.S_mse_89583

theorem main : ∀ n : ℕ, 3 ≤ n → (1 + 1 / (n : ℝ)) ^ n < n := by
  sorry

end OMA.S_mse_89583
