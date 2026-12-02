import Mathlib

/-!
# The last digit of p^4 - 1 is 0 for a prime p > 5

The question asks for a proof that if `p > 5` is prime, the last digit of `p^4 - 1` is `0`.
Formalized here: for a prime `p > 5`, `10` divides `p ^ 4 - 1`.

Source: https://math.stackexchange.com/questions/935417
-/

namespace OMA.S_mse_935417

theorem main : ∀ p : ℕ, p.Prime → 5 < p → 10 ∣ p ^ 4 - 1 := by
  sorry

end OMA.S_mse_935417
