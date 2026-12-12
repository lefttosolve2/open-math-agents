import Mathlib

/-!
# 3 is the only Mersenne prime ending in the digit 3

The question: are there Mersenne primes other than `3` that end in the digit `3`? No. Stated for every prime of the form `2ⁿ − 1`. If `2ⁿ − 1` ends in `3`, then `2ⁿ ≡ 4 (mod 5)`, which forces `n ≡ 2 (mod 4)`; so `n = 2m` and `2ⁿ − 1 = (2ᵐ − 1)(2ᵐ + 1)`, and primality forces `2ᵐ − 1 = 1`, i.e. `2ⁿ − 1 = 3`.

Source: https://math.stackexchange.com/questions/1396012
-/

namespace OMA.S_mse_1396012

theorem main : ∀ n : ℕ, (2 ^ n - 1).Prime → (2 ^ n - 1) % 10 = 3 → 2 ^ n - 1 = 3 := by
  sorry

end OMA.S_mse_1396012
