import Mathlib

/-!
# Odd prime divisors of n^2 + 1 are of the form 4k + 1

The question asks for a proof that every odd prime divisor of `n^2 + 1` has the form `4k + 1`.
Formalized here: for natural numbers `n` and a prime `p ≠ 2` with `p ∣ n ^ 2 + 1`, `p % 4 = 1`.

Source: https://math.stackexchange.com/questions/926561
-/

namespace OMA.S_mse_926561

theorem main : ∀ n p : ℕ, p.Prime → p ≠ 2 → p ∣ n ^ 2 + 1 → p % 4 = 1 := by
  sorry

end OMA.S_mse_926561
