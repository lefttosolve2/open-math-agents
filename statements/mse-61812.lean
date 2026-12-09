import Mathlib

/-!
# 3ˣ + 4ˣ = 5ˣ has the unique real solution x = 2

The question: prove that `3ˣ + 4ˣ = 5ˣ` has only one real solution, `x = 2`. Dividing by `5ˣ` gives `(3/5)ˣ + (4/5)ˣ = 1`; both terms are strictly decreasing in `x` and the sum is `1` at `x = 2`.

Source: https://math.stackexchange.com/questions/61812
-/

namespace OMA.S_mse_61812

theorem main : ∀ x : ℝ, (3 : ℝ) ^ x + (4 : ℝ) ^ x = (5 : ℝ) ^ x ↔ x = 2 := by
  sorry

end OMA.S_mse_61812
