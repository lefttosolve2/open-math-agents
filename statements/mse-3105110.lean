import Mathlib

/-!
# 4^n > binom(2n, n)

The question asks for a proof that `4^n > C(2n, n)`.
Formalized here: for every positive natural number `n`, `(2 * n).choose n < 4 ^ n` (for `n = 0` both sides equal `1`).

Source: https://math.stackexchange.com/questions/3105110
-/

namespace OMA.S_mse_3105110

theorem main : ∀ n : ℕ, 0 < n → Nat.choose (2 * n) n < 4 ^ n := by
  sorry

end OMA.S_mse_3105110
