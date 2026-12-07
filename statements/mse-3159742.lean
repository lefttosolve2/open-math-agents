import Mathlib

/-!
# (2n)^{1/n} → 1

The question: prove `lim (2n)^{1/n} = 1`. The power is the real power. Writing `x = 2n`, `(2n)^{1/n} = x^{1/((1/2)x)}`, and `x^{a/(bx + c)} → 1` as `x → ∞` for `b ≠ 0`.

Source: https://math.stackexchange.com/questions/3159742
-/

namespace OMA.S_mse_3159742

theorem main : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ)) ^ ((1 : ℝ) / n)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_3159742
