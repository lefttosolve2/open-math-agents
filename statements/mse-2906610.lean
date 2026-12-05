import Mathlib

/-!
# 133 divides 11^{n+2} + 12^{2n+1} for every natural n

The question asks how to prove that for every natural `n`, the number `11^{n+2} + 12^{2n+1}` is divisible by `133`.

Source: https://math.stackexchange.com/questions/2906610
-/

namespace OMA.S_mse_2906610

theorem main : ∀ n : ℕ, 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_2906610
