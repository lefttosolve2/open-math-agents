import Mathlib

/-!
# 3^(n+1) divides 2^(3^n) + 1

The question asks to prove by induction that `2^(3^n) + 1` is divisible by `3^(n+1)`. Formalized for every natural `n`; the step uses `x^3 + 1 = (x + 1)(x^2 - x + 1)` with `3 ∣ x^2 - x + 1` when `x ≡ -1 (mod 3)`.

Source: https://math.stackexchange.com/questions/2411847
-/

namespace OMA.S_mse_2411847

theorem main : ∀ n : ℕ, 3 ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := by
  sorry

end OMA.S_mse_2411847
