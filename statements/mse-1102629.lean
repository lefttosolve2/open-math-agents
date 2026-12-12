import Mathlib

/-!
# The sequence x_{n+1} = x_n + 1/x_n diverges

The question takes `x_1 = a > 0` and `x_{n+1} = x_n + 1/x_n` and asks whether `(x_n)` converges.
Formalized here as the answer: it has no finite limit.

Source: https://math.stackexchange.com/questions/1102629
-/

namespace OMA.S_mse_1102629

theorem main : ∀ (a : ℝ) (x : ℕ → ℝ), 0 < a → x 1 = a → (∀ n : ℕ, 1 ≤ n → x (n + 1) = x n + 1 / x n) → ¬ ∃ L : ℝ, Filter.Tendsto x Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1102629
