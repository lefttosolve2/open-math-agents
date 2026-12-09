import Mathlib

/-!
# (aⁿ⁺¹ + bⁿ⁺¹)/(aⁿ + bⁿ) → b when 0 < a < b

The question: for `0 < a < b`, compute `lim (aⁿ⁺¹ + bⁿ⁺¹)/(aⁿ + bⁿ)`; the asker got `b` and asked whether that can be right since `a` drops out. It is: dividing top and bottom by `bⁿ` gives `(a(a/b)ⁿ + b)/((a/b)ⁿ + 1)`, and `(a/b)ⁿ → 0`.

Source: https://math.stackexchange.com/questions/4070280
-/

namespace OMA.S_mse_4070280

theorem main : ∀ a b : ℝ, 0 < a → a < b → Filter.Tendsto (fun n : ℕ => (a ^ (n + 1) + b ^ (n + 1)) / (a ^ n + b ^ n)) Filter.atTop (nhds b) := by
  sorry

end OMA.S_mse_4070280
