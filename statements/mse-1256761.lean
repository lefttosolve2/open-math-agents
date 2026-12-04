import Mathlib

/-!
# 6 divides 8^n - 2^n for all n >= 0

The question asks to prove by induction that `8^n - 2^n` is a multiple of `6` for all integers `n ≥ 0`.
Formalized here for natural `n`, with `-` in `ℕ` (`2^n ≤ 8^n`, so nothing truncates).

Source: https://math.stackexchange.com/questions/1256761
-/

namespace OMA.S_mse_1256761

theorem main : ∀ n : ℕ, 6 ∣ 8 ^ n - 2 ^ n := by
  sorry

end OMA.S_mse_1256761
