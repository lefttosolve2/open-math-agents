import Mathlib

/-!
# 2^n + 2^n = 2^(n+1)

The question asks why `2^n + 2^n = 2^(n+1)`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/907297
-/

namespace OMA.S_mse_907297

theorem main : ∀ n : ℕ, 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by
  sorry

end OMA.S_mse_907297
