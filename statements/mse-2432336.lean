import Mathlib

/-!
# 3^n > n^4 for n ≥ 8

The question asks for a proof that `3^n > n^4` when `n ≥ 8`.
Formalized here: for natural `n ≥ 8`, `n^4 < 3^n`.

Source: https://math.stackexchange.com/questions/2432336
-/

namespace OMA.S_mse_2432336

theorem main : ∀ n : ℕ, 8 ≤ n → n ^ 4 < 3 ^ n := by
  sorry

end OMA.S_mse_2432336
