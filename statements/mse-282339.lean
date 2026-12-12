import Mathlib

/-!
# ω(z^(1/ω) − 1) → ln z as ω → ∞

The question: prove the limit representation `ln z = lim_{ω→∞} ω(z^(1/ω) − 1)`. Stated for every real `z > 0`, with `ω` real and `z^(1/ω)` the real power. With `t = 1/ω → 0⁺`, the expression is `(zᵗ − 1)/t`, the difference quotient of `t ↦ zᵗ` at `0`, whose derivative there is `ln z`.

Source: https://math.stackexchange.com/questions/282339
-/

namespace OMA.S_mse_282339

theorem main : ∀ z : ℝ, 0 < z → Filter.Tendsto (fun ω : ℝ => ω * (z ^ (1 / ω) - 1)) Filter.atTop (nhds (Real.log z)) := by
  sorry

end OMA.S_mse_282339
