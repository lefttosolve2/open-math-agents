import Mathlib

/-!
# If (p − 1)/4 and (p + 1)/2 are prime along with p, then p = 13

The question asks: suppose `p` is a prime number such that `(p − 1)/4` and `(p + 1)/2` are also primes; show that `p = 13`.
Formalized here with `q = (p − 1)/4` and `r = (p + 1)/2` given as exact quotients: `p = 4q + 1` and `p + 1 = 2r`.

Source: https://math.stackexchange.com/questions/634443
-/

namespace OMA.S_mse_634443

theorem main : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p = 4 * q + 1 → p + 1 = 2 * r → p = 13 := by
  sorry

end OMA.S_mse_634443
