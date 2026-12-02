import Mathlib

/-!
# For which positive n is 5^n > n!

The question asks, using induction, for all positive `n` such that `5^n > n!`; the expected answer is `n = 1, ..., 11`.
Formalized here: for positive natural `n`, `n! < 5 ^ n ↔ n ≤ 11`.

Source: https://math.stackexchange.com/questions/3327592
-/

namespace OMA.S_mse_3327592

theorem main : ∀ n : ℕ, 0 < n → (Nat.factorial n < 5 ^ n ↔ n ≤ 11) := by
  sorry

end OMA.S_mse_3327592
