import Mathlib

/-!
# For a > 0 and real b, n^b/(1 + a)^n → 0

The question: if `a, b ∈ ℝ` with `a > 0`, prove that `n^b/(1 + a)^n → 0` as `n → ∞`. Here `n^b` is the real power. With `c = log(1 + a) > 0`, `(1 + a)^n = e^{cn}`, and `x^b e^{−cx} → 0` as `x → ∞`.

Source: https://math.stackexchange.com/questions/3005538
-/

namespace OMA.S_mse_3005538

theorem main : ∀ a b : ℝ, 0 < a → Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ b / (1 + a) ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_3005538
