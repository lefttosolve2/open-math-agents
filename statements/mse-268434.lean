import Mathlib

/-!
# The sum of n/2^n from n = 1 to N

The question asks for a proof of `∑_{n=1}^N n/2^n = (2^(N+1) - N - 2)/2^N`.
Formalized here: that identity in the rationals, with the sum indexed from `0` to `N - 1`.

Source: https://math.stackexchange.com/questions/268434
-/

namespace OMA.S_mse_268434

theorem main : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n : ℚ) + 1) / 2 ^ (n + 1) = (2 ^ (N + 1) - N - 2) / 2 ^ N := by
  sorry

end OMA.S_mse_268434
