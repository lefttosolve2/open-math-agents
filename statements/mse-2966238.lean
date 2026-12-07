import Mathlib

/-!
# (x − 1)/(√x − 1) → 1 as x → 0⁺

The question: show `lim_{x→0} (x − 1)/(√x − 1) = 1`. The function is defined for `x ≥ 0`, so the limit is taken within `x ≥ 0` (from the right). For `0 ≤ x < 1`, `x − 1 = (√x − 1)(√x + 1)`, so the quotient is `√x + 1`, which tends to `1`.

Source: https://math.stackexchange.com/questions/2966238
-/

namespace OMA.S_mse_2966238

theorem main : Filter.Tendsto (fun x : ℝ => (x - 1) / (Real.sqrt x - 1)) (nhdsWithin 0 (Set.Ici 0)) (nhds 1) := by
  sorry

end OMA.S_mse_2966238
