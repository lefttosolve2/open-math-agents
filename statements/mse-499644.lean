import Mathlib

/-!
# Odd prime divisors of n^2 + n + 1 other than 3 are ≡ 1 (mod 6)

The question asks to show that the odd prime divisors of `n^2 + n + 1` that are different from `3` are of the form `6k + 1`. Formalized for natural `n`; the residue of `n` has multiplicative order `3` modulo `p`.

Source: https://math.stackexchange.com/questions/499644
-/

namespace OMA.S_mse_499644

theorem main : ∀ n p : ℕ, p.Prime → p ≠ 3 → p % 2 = 1 → p ∣ n ^ 2 + n + 1 → p % 6 = 1 := by
  sorry

end OMA.S_mse_499644
