import Mathlib

/-!
# 3ⁿ ≥ 1 + 2ⁿ for every natural n ≥ 1

The question: use induction to prove `3ⁿ ≥ 1 + 2ⁿ` for all natural numbers (from `n = 1`; it fails at `n = 0`). Base `3 ≥ 3`; step `3^{n+1} = 3·3ⁿ ≥ 3 + 3·2ⁿ ≥ 1 + 2^{n+1}`.

Source: https://math.stackexchange.com/questions/1478379
-/

namespace OMA.S_mse_1478379

theorem main : ∀ n : ℕ, 1 ≤ n → 3 ^ n ≥ 1 + 2 ^ n := by
  sorry

end OMA.S_mse_1478379
