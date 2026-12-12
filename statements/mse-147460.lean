import Mathlib

/-!
# 2^(3n+2) + 5^(n+1) is divisible by 3

The question asks to prove by induction that `2^{3n+2} + 5^{n+1}` is divisible by `3`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/147460
-/

namespace OMA.S_mse_147460

theorem main : ∀ n : ℕ, 3 ∣ 2 ^ (3 * n + 2) + 5 ^ (n + 1) := by
  sorry

end OMA.S_mse_147460
