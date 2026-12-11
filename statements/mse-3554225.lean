import Mathlib

/-!
# 2^(3n) ≡ 1 mod 7

The question asks to prove that `2^(3n) ≡ 1 (mod 7)` for every positive integer `n`.
Formalized here: `2 ^ (3 * n) % 7 = 1` for every natural number `n`.

Source: https://math.stackexchange.com/questions/3554225
-/

namespace OMA.S_mse_3554225

theorem main : ∀ n : ℕ, 2 ^ (3 * n) % 7 = 1 := by
  sorry

end OMA.S_mse_3554225
