import Mathlib

/-!
# (sin x + 1)/|x| → 0 as x → ∞

The question: determine whether `lim_{x→∞} (sin(x) + 1)/|x|` exists and compute it. It exists and equals `0`: for `x > 0`, `0 ≤ (sin x + 1)/|x| ≤ 2/x`, and `2/x → 0` (squeeze).

Source: https://math.stackexchange.com/questions/1794030
-/

namespace OMA.S_mse_1794030

theorem main : Filter.Tendsto (fun x : ℝ => (Real.sin x + 1) / |x|) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1794030
