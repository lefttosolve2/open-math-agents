import Mathlib

/-!
# 5^n ≡ 8n^2 - 4n + 1 (mod 64)

The question asks to prove that `5^n ≡ 8n^2 - 4n + 1 (mod 64)` for every natural number `n`, by induction. Computed in `ℤ`.

Source: https://math.stackexchange.com/questions/3958964
-/

namespace OMA.S_mse_3958964

theorem main : ∀ n : ℕ, (5 : ℤ) ^ n ≡ 8 * (n : ℤ) ^ 2 - 4 * n + 1 [ZMOD 64] := by
  sorry

end OMA.S_mse_3958964
