import Mathlib

/-!
# If a_n/n → 2 then a_n − n → ∞

The question: for a real sequence with `lim a_n/n = 2`, show `lim (a_n − n) = ∞`. Eventually `a_n/n > 3/2`, so `a_n − n > n/2`, which tends to infinity.

Source: https://math.stackexchange.com/questions/1430726
-/

namespace OMA.S_mse_1430726

theorem main : ∀ a : ℕ → ℝ, Filter.Tendsto (fun n => a n / n) Filter.atTop (nhds 2) → Filter.Tendsto (fun n => a n - n) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mse_1430726
