import Mathlib

/-!
# Some real number is at least the average

The question asks for a proof that at least one of `a_1, ..., a_n` is greater than or equal to their average.
Formalized here: for any `a : Fin (n+1) → ℝ` there is an index `i` with `(∑ a) / (n+1) ≤ a i`.

Source: https://math.stackexchange.com/questions/595091
-/

namespace OMA.S_mse_595091

theorem main : ∀ (n : ℕ) (a : Fin (n + 1) → ℝ), ∃ i, (∑ j, a j) / ((n : ℝ) + 1) ≤ a i := by
  sorry

end OMA.S_mse_595091
