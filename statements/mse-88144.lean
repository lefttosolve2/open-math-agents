import Mathlib

/-!
# C(n, k) is nondecreasing in n for n ≥ k

The question asks how to prove that the binomial coefficient `C(n, k)` is monotonically nondecreasing in `n` for `n ≥ k`.
Formalized here as `C(n, k) ≤ C(n+1, k)` for natural `k ≤ n`.

Source: https://math.stackexchange.com/questions/88144
-/

namespace OMA.S_mse_88144

theorem main : ∀ n k : ℕ, k ≤ n → Nat.choose n k ≤ Nat.choose (n + 1) k := by
  sorry

end OMA.S_mse_88144
