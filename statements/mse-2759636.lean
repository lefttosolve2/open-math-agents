import Mathlib

/-!
# (1/(n+1)) * C(2n, n) is a positive integer

The question asks for a proof that `(1/(n+1)) * binom(2n, n)` is a positive integer for `n ≥ 0`.
Formalized here: for every natural `n` there is a positive natural `k` whose cast to `ℚ` equals `(1 / (n + 1)) * binom(2n, n)`.

Source: https://math.stackexchange.com/questions/2759636
-/

namespace OMA.S_mse_2759636

theorem main : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ (k : ℚ) = (1 / ((n : ℚ) + 1)) * (((2 * n).choose n : ℕ) : ℚ) := by
  sorry

end OMA.S_mse_2759636
