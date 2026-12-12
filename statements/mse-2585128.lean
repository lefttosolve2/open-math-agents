import Mathlib

/-!
# Strict inequality d(x_n, x) < e need not pass to the limit

The question asks whether `d(x_n, x) < ε` for all `n` and `x_n → y` imply `d(y, x) < ε`. It does not: only `≤` survives.
Formalized here: the claim fails in the reals (take `x_n = 1 - 1/(n+1)`, `x = 0`, `ε = 1`, `y = 1`).

Source: https://math.stackexchange.com/questions/2585128
-/

namespace OMA.S_mse_2585128

theorem main : ¬ ∀ (u : ℕ → ℝ) (x y ε : ℝ), (∀ n, dist (u n) x < ε) → Filter.Tendsto u Filter.atTop (nhds y) → dist y x < ε := by
  sorry

end OMA.S_mse_2585128
