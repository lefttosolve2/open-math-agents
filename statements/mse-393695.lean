import Mathlib

/-!
# 3^n > n^4 for n ≥ 8

The question asks for a proof that `3^n > n^4` if `n ≥ 8`.
Formalized here: for every natural number `n ≥ 8`, `n ^ 4 < 3 ^ n`.

Source: https://math.stackexchange.com/questions/393695
-/

namespace OMA.S_mse_393695

theorem main : ∀ n : ℕ, 8 ≤ n → n ^ 4 < 3 ^ n := by
  sorry

end OMA.S_mse_393695
