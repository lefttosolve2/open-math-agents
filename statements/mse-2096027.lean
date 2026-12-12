import Mathlib

/-!
# ∛(x + 2)/√(x + 3) → 0 as x → ∞

The question: find `lim_{x→∞} ∛(x + 2)/√(x + 3)` without conjugates. The limit is `0`, over real `x`; the cube root is the real power `(x + 2)^(1/3)`, which is the cube root for `x ≥ −2`. For `x ≥ 0` the quotient lies between `0` and `(x + 3)^(1/3)/(x + 3)^(1/2) = (x + 3)^(−1/6)`.

Source: https://math.stackexchange.com/questions/2096027
-/

namespace OMA.S_mse_2096027

theorem main : Filter.Tendsto (fun x : ℝ => (x + 2) ^ (1 / 3 : ℝ) / Real.sqrt (x + 3)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2096027
