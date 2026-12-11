import Mathlib

/-!
# 2n + 1 <= 2^n for n >= 3

The question asks for an induction proof of `2n + 1 ≤ 2^n` for `n = 3, 4, ...`.
Formalized here: that inequality for every natural number `n ≥ 3`.

Source: https://math.stackexchange.com/questions/659060
-/

namespace OMA.S_mse_659060

theorem main : ∀ n : ℕ, 3 ≤ n → 2 * n + 1 ≤ 2 ^ n := by
  sorry

end OMA.S_mse_659060
