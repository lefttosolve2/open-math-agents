import Mathlib

/-!
# 6^(n+2) + 7^(2n+1) is divisible by 43

The question asks to prove by induction that `6^{n+2} + 7^{2n+1}` is divisible by `43` for `n ≥ 1`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/794536
-/

namespace OMA.S_mse_794536

theorem main : ∀ n : ℕ, 1 ≤ n → 43 ∣ 6 ^ (n + 2) + 7 ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_794536
