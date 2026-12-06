import Mathlib

/-!
# a₀ = 3, a_{n+1} = √(3a_n − 2) is strictly decreasing

The question: show the sequence `a_{n+1} = √(3a_n − 2)`, `a_0 = 3` is monotone (decreasing). By induction `a_n > 2`, and for `a > 2`, `3a − 2 < a²` since `(a − 1)(a − 2) > 0`, so `a_{n+1} < a_n`.

Source: https://math.stackexchange.com/questions/1435402
-/

namespace OMA.S_mse_1435402

theorem main : ∀ a : ℕ → ℝ, a 0 = 3 → (∀ n, a (n + 1) = Real.sqrt (3 * a n - 2)) → StrictAnti a := by
  sorry

end OMA.S_mse_1435402
