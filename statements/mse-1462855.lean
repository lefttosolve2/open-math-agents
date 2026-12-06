import Mathlib

/-!
# There are unbounded sequences xₙ ≠ yₙ with xₙ − yₙ → 0

The question: show that there exist unbounded sequences `x_n ≠ y_n` with `x_n − y_n → 0`. Stated with "unbounded" as not bounded above. Take `x_n = n + 1/(n+1)` and `y_n = n`.

Source: https://math.stackexchange.com/questions/1462855
-/

namespace OMA.S_mse_1462855

theorem main : ∃ x y : ℕ → ℝ, (∀ n, x n ≠ y n) ∧ ¬ BddAbove (Set.range x) ∧ ¬ BddAbove (Set.range y) ∧ Filter.Tendsto (fun n => x n - y n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1462855
