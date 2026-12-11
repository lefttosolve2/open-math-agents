import Mathlib

/-!
# ∑ n/3ⁿ = 3/4

The question: prove `∑_{n=1}^∞ n/3ⁿ = 3/4`. The series is indexed from `n = 0` here; the `n = 0` term is `0`, so the sum is the same. It is the series `∑ n rⁿ = r/(1 − r)²` at `r = 1/3`.

Source: https://math.stackexchange.com/questions/2131479
-/

namespace OMA.S_mse_2131479

theorem main : HasSum (fun n : ℕ => (n : ℝ) / 3 ^ n) (3 / 4) := by
  sorry

end OMA.S_mse_2131479
