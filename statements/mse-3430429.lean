import Mathlib

/-!
# n·x·(1 − x²)ⁿ → 0 for every x ∈ [0, 1]

The question: show that `n x (1 − x²)ⁿ → 0` as `n → ∞` for `x ∈ [0, 1]`. At `x = 0` every term is `0`; for `0 < x ≤ 1`, `r = 1 − x²` lies in `[0, 1)` and `n rⁿ → 0`.

Source: https://math.stackexchange.com/questions/3430429
-/

namespace OMA.S_mse_3430429

theorem main : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Filter.Tendsto (fun n : ℕ => (n : ℝ) * x * (1 - x ^ 2) ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_3430429
