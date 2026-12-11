import Mathlib

/-!
# n(n+1)/2 - 1 is prime only for n = 2 and n = 3

The question asks for all positive integers `n > 1` such that `n(n+1)/2 - 1` is a prime.
Formalized here as: for `n > 1`, `n(n+1)/2 - 1` is prime if and only if `n = 2` or `n = 3`.

Source: https://math.stackexchange.com/questions/2015577
-/

namespace OMA.S_mse_2015577

theorem main : ∀ n : ℕ, 1 < n → ((n * (n + 1) / 2 - 1).Prime ↔ n = 2 ∨ n = 3) := by
  sorry

end OMA.S_mse_2015577
