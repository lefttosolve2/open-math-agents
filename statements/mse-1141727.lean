import Mathlib

/-!
# If x_n < 0 and x_n → 0 then 1/x_n → -∞

The question asks for a proof that if `x_n < 0` for all `n` and `lim x_n = 0`, then `lim 1/x_n = -∞`.
Formalized here: for a real sequence `x` with `x n < 0` for all `n` that tends to `0`, `fun n => 1 / x n` tends to `-∞` (`Filter.atBot`).

Source: https://math.stackexchange.com/questions/1141727
-/

namespace OMA.S_mse_1141727

theorem main : ∀ x : ℕ → ℝ, (∀ n, x n < 0) → Filter.Tendsto x Filter.atTop (nhds 0) →
    Filter.Tendsto (fun n => 1 / x n) Filter.atTop Filter.atBot := by
  sorry

end OMA.S_mse_1141727
