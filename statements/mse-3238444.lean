import Mathlib

/-!
# n^{3/2} ≤ 2ⁿ/n for n ≥ 8

The question: prove `n^{3/2} ≤ 2ⁿ/n` for all `n ≥ 8` (the post asks how to do it by induction; the statement records the inequality). The power is the real power. Squaring, the claim is `n⁵ ≤ 4ⁿ`, which holds at `n = 8` and passes from `n` to `n + 1` because `(n + 1)⁵ ≤ (9n/8)⁵ ≤ 4n⁵`.

Source: https://math.stackexchange.com/questions/3238444
-/

namespace OMA.S_mse_3238444

theorem main : ∀ n : ℕ, 8 ≤ n → (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 ^ n / n := by
  sorry

end OMA.S_mse_3238444
