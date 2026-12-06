import Mathlib

/-!
# If m, m + 2, m + 4 are all prime then m = 3

The question: prove that if `m`, `m + 2`, `m + 4` are all primes then `m = 3`. Stated for natural `m`. One of the three is divisible by `3`, so it equals `3`; only `m = 3` is possible.

Source: https://math.stackexchange.com/questions/1455872
-/

namespace OMA.S_mse_1455872

theorem main : ∀ m : ℕ, m.Prime → (m + 2).Prime → (m + 4).Prime → m = 3 := by
  sorry

end OMA.S_mse_1455872
