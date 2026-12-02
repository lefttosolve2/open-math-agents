import Mathlib

/-!
# 12 divides 3^n + 7^(n-1) + 8

The question asks for a proof by induction that `3^n + 7^(n-1) + 8` is divisible by `12` for `n ≥ 1`.
Formalized here: for every natural number `m` (so `n = m + 1`), `(12 : ℤ) ∣ 3 ^ (m + 1) + 7 ^ m + 8`.

Source: https://math.stackexchange.com/questions/494404
-/

namespace OMA.S_mse_494404

theorem main : ∀ m : ℕ, (12 : ℤ) ∣ 3 ^ (m + 1) + 7 ^ m + 8 := by
  sorry

end OMA.S_mse_494404
