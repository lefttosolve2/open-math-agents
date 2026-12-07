import Mathlib

/-!
# If aₙ → 2, then 1/(aₙ² − 2) → 1/2

The question: assume `aₙ → 2`; prove that `1/(aₙ² − 2) → 1/2`. The map `t ↦ 1/(t² − 2)` is continuous at `2`, where `t² − 2 = 2 ≠ 0`.

Source: https://math.stackexchange.com/questions/4249690
-/

namespace OMA.S_mse_4249690

theorem main : ∀ a : ℕ → ℝ, Filter.Tendsto a Filter.atTop (nhds 2) → Filter.Tendsto (fun n => 1 / (a n ^ 2 - 2)) Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_mse_4249690
