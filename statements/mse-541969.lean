import Mathlib

/-!
# ∑_{n≥0} n/3^n = 3/4

The question asks to prove `∑_{n=0}^∞ n/3^n = 3/4`.
Formalized as a `tsum` over ℕ in ℝ.

Source: https://math.stackexchange.com/questions/541969
-/

namespace OMA.S_mse_541969

theorem main : ∑' n : ℕ, (n : ℝ) / 3 ^ n = 3 / 4 := by
  sorry

end OMA.S_mse_541969
