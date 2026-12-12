import Mathlib

/-!
# (√(5 − x) − 2)/(√(2 − x) − 1) → 1/2 as x → 1

The question: evaluate `lim_{x→1} (√(5 − x) − 2)/(√(2 − x) − 1)` without L'Hôpital. The limit is `1/2`, taken over `x ≠ 1` (the punctured neighbourhood of `1`). For `x < 2`, `x ≠ 1`, rationalising gives `(√(2 − x) + 1)/(√(5 − x) + 2)`, which is continuous at `1` with value `2/4`.

Source: https://math.stackexchange.com/questions/291818
-/

namespace OMA.S_mse_291818

theorem main : Filter.Tendsto (fun x : ℝ => (Real.sqrt (5 - x) - 2) / (Real.sqrt (2 - x) - 1)) (nhdsWithin 1 {1}ᶜ) (nhds (1 / 2)) := by
  sorry

end OMA.S_mse_291818
