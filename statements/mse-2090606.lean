import Mathlib

/-!
# (eˣ − 1)^(1/x) → e as x → ∞

The question: compute `lim_{x→∞} (eˣ − 1)^(1/x)` (the asker found `e`). The limit is `e`, over real `x`, with the real power. For `x ≥ 1`, `eˣ/2 ≤ eˣ − 1 ≤ eˣ`, so the expression lies between `(1/2)^(1/x)·e` and `e`, and `(1/2)^(1/x) → 1`.

Source: https://math.stackexchange.com/questions/2090606
-/

namespace OMA.S_mse_2090606

theorem main : Filter.Tendsto (fun x : ℝ => (Real.exp x - 1) ^ (1 / x)) Filter.atTop (nhds (Real.exp 1)) := by
  sorry

end OMA.S_mse_2090606
