import Mathlib

/-!
# For n > 0, n²/(n+1) is never an integer

The question: prove that for an integer `n > 0`, `n²/(n+1)` is never an integer. Stated as `n + 1 ∤ n²` for natural `n > 0`. Writing `n = m + 1`, `n² = (n + 1)m + 1`, so `n + 1 ∣ n²` would give `n + 1 ∣ 1`, impossible for `n + 1 ≥ 2`.

Source: https://math.stackexchange.com/questions/1507393
-/

namespace OMA.S_mse_1507393

theorem main : ∀ n : ℕ, 0 < n → ¬ (n + 1 ∣ n ^ 2) := by
  sorry

end OMA.S_mse_1507393
