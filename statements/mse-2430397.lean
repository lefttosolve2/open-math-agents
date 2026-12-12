import Mathlib

/-!
# n 4^(n+1) - (n+1) 4^n + 1 is divisible by 9

The question asks for a proof that `u_n = n·4^(n+1) − (n+1)·4^n + 1` is divisible by `9` for every natural `n`.
Formalized here: for every natural number `n`, `9 ∣ n * 4 ^ (n + 1) - (n + 1) * 4 ^ n + 1` in `ℤ`.

Source: https://math.stackexchange.com/questions/2430397
-/

namespace OMA.S_mse_2430397

theorem main : ∀ n : ℕ, (9 : ℤ) ∣ (n : ℤ) * 4 ^ (n + 1) - ((n : ℤ) + 1) * 4 ^ n + 1 := by
  sorry

end OMA.S_mse_2430397
