import Mathlib

/-!
# If aₙ → L and aₙ − bₙ → 0 then bₙ → L

The question: suppose `a_n → L`; show that if `a_n − b_n → 0` then `b_n → L`. Stated for real sequences. `b_n = a_n − (a_n − b_n) → L − 0`.

Source: https://math.stackexchange.com/questions/1468536
-/

namespace OMA.S_mse_1468536

theorem main : ∀ (a b : ℕ → ℝ) (L : ℝ), Filter.Tendsto a Filter.atTop (nhds L) → Filter.Tendsto (fun n => a n - b n) Filter.atTop (nhds 0) → Filter.Tendsto b Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1468536
