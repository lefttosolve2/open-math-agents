import Mathlib

/-!
# T(2) = 2, T(2^k) = 2T(2^(k-1)) + 2^k gives T(2^k) = k 2^k

The question asks to prove by induction the solution of `T(2) = 2`, `T(n) = 2T(n/2) + n` for `n = 2^k`, `k > 1`, namely `T(n) = n log₂ n`.
Formalized here on powers of two: `T(2^k) = k·2^k` for every `k ≥ 1`.

Source: https://math.stackexchange.com/questions/907558
-/

namespace OMA.S_mse_907558

theorem main : ∀ T : ℕ → ℕ, T 2 = 2 → (∀ k : ℕ, 1 ≤ k → T (2 ^ (k + 1)) = 2 * T (2 ^ k) + 2 ^ (k + 1)) → ∀ k : ℕ, 1 ≤ k → T (2 ^ k) = k * 2 ^ k := by
  sorry

end OMA.S_mse_907558
