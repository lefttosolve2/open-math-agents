import Mathlib

/-!
# T(2) = 2, T(n) = 2T(n/2) + n for n = 2^k: T(n) = n lg n

The question asks to prove by induction that for `n ≥ 2` an exact power of `2`, the recurrence `T(2) = 2`, `T(n) = 2T(n/2) + n` (`n = 2^k`, `k > 1`) has solution `T(n) = n lg n`.
Formalized here with `n = 2^k`: `T(2^k) = 2^k · k` for every `k ≥ 1`.

Source: https://math.stackexchange.com/questions/108470
-/

namespace OMA.S_mse_108470

theorem main : ∀ T : ℕ → ℕ, T 2 = 2 → (∀ k : ℕ, 2 ≤ k → T (2 ^ k) = 2 * T (2 ^ (k - 1)) + 2 ^ k) → ∀ k : ℕ, 1 ≤ k → T (2 ^ k) = 2 ^ k * k := by
  sorry

end OMA.S_mse_108470
