import Mathlib

/-!
# inf {1/2ⁿ : n ∈ ℕ} = 0

The question: find the infimum of `{1/2^x : x ∈ ℕ}` and prove it. The infimum is `0`: every term is positive, and `1/2ⁿ → 0`.

Source: https://math.stackexchange.com/questions/4257225
-/

namespace OMA.S_mse_4257225

theorem main : sInf (Set.range fun n : ℕ => (1 : ℝ) / 2 ^ n) = 0 := by
  sorry

end OMA.S_mse_4257225
