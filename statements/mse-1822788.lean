import Mathlib

/-!
# a_1 = 1, a_{n+1} = sqrt(3a_n - 1) is increasing

The question asks to show by induction that the sequence `a_1 = 1`, `a_{n+1} = √(3a_n - 1)` is increasing.
Formalized here for a real sequence: `a_n < a_{n+1}` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1822788
-/

namespace OMA.S_mse_1822788

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → (∀ n : ℕ, 1 ≤ n → a (n + 1) = Real.sqrt (3 * a n - 1)) → ∀ n : ℕ, 1 ≤ n → a n < a (n + 1) := by
  sorry

end OMA.S_mse_1822788
