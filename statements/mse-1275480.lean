import Mathlib

/-!
# 7 divides 12^n + 2*5^(n-1)

The question asks for a proof by induction that `12^n + 2·5^(n-1)` is a multiple of `7` for `n ≥ 1`.
Formalized here: for every natural number `m` (so `n = m + 1`), `(7 : ℤ) ∣ 12 ^ (m + 1) + 2 * 5 ^ m`.

Source: https://math.stackexchange.com/questions/1275480
-/

namespace OMA.S_mse_1275480

theorem main : ∀ m : ℕ, (7 : ℤ) ∣ 12 ^ (m + 1) + 2 * 5 ^ m := by
  sorry

end OMA.S_mse_1275480
