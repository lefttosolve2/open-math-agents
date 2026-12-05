import Mathlib

/-!
# The sequence X_n = sqrt(5 X_(n-1) + 6) with X_1 = 2 converges

The question takes `X_1 = 2` and `X_n = √(5 X_{n-1} + 6)` and asks for a proof that the sequence converges (without using the value of the limit).
Formalized here with the index shifted to start at 0: `X 0 = 2` and `X (n+1) = √(5 X n + 6)`; the conclusion is that `X` tends to some real limit.

Source: https://math.stackexchange.com/questions/932638
-/

namespace OMA.S_mse_932638

theorem main : ∀ X : ℕ → ℝ, X 0 = 2 → (∀ n, X (n + 1) = Real.sqrt (5 * X n + 6)) → ∃ L : ℝ, Filter.Tendsto X Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_932638
