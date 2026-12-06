import Mathlib

/-!
# ∑ n e^(−na) converges for a > 0

The question: show that `∑ n e^{−na}` converges for `a > 0`. Stated from `n = 0` (the first term is `0`). With `r = e^{−a}`, `0 < r < 1` and the term is `n rⁿ`, which is summable.

Source: https://math.stackexchange.com/questions/1300689
-/

namespace OMA.S_mse_1300689

theorem main : ∀ a : ℝ, 0 < a → Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ) * a)) := by
  sorry

end OMA.S_mse_1300689
