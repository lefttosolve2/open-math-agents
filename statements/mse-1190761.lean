import Mathlib

/-!
# x^(1/n) → 1 for every x > 0

The question: prove that `lim_{n → ∞} x^{1/n} = 1`. Stated for real `x > 0`. Write `x^{1/n} = exp((log x)/n)`; since `(log x)/n → 0` and `exp` is continuous, the limit is `exp 0 = 1`.

Source: https://math.stackexchange.com/questions/1190761
-/

namespace OMA.S_mse_1190761

theorem main : ∀ x : ℝ, 0 < x → Filter.Tendsto (fun n : ℕ => x ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1190761
