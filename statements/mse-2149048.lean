import Mathlib

/-!
# There is no prime p with 3p + 1 a perfect cube

The question asks which primes `p` make `3p + 1` a perfect cube. There are none: if `3p + 1 = n^3` then `n = 3t + 1` and `p = 3t(3t^2 + 3t + 1)`, which is never prime.
Formalized as: for every prime `p` and natural `n`, `3p + 1 ≠ n^3`.

Source: https://math.stackexchange.com/questions/2149048
-/

namespace OMA.S_mse_2149048

theorem main : ∀ p n : ℕ, p.Prime → 3 * p + 1 ≠ n ^ 3 := by
  sorry

end OMA.S_mse_2149048
