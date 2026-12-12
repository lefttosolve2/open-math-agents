import Mathlib

/-!
# 48 divides 23^(2n) + 31^(2n) + 46

The question: prove by induction that `23^{2n} + 31^{2n} + 46` is divisible by `48` for all integers `n ≥ 0`. If `23^{2k} + 31^{2k} + 46 = 48m`, then the next term equals `48(529m − 506 + 9·31^{2k})`.

Source: https://math.stackexchange.com/questions/2897908
-/

namespace OMA.S_mse_2897908

theorem main : ∀ n : ℕ, (48 : ℤ) ∣ 23 ^ (2 * n) + 31 ^ (2 * n) + 46 := by
  sorry

end OMA.S_mse_2897908
