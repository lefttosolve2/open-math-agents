import Mathlib

/-!
# (α + n)/(β + n) → 1

The question: prove that `lim_{n→∞} (α + n)/(β + n) = 1`. Stated for real `α, β` with `n` running over `ℕ`. For `n > |β|`, the term equals `(α/n + 1)/(β/n + 1)`, and `1/n → 0`.

Source: https://math.stackexchange.com/questions/2508799
-/

namespace OMA.S_mse_2508799

theorem main : ∀ α β : ℝ, Filter.Tendsto (fun n : ℕ => (α + n) / (β + n)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_2508799
