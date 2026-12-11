import Mathlib

/-!
# Every square is of the form 3k or 3k + 1, never 3k + 2

The question asks to prove that the square of every integer is of the form `3k + 1` or `3k`, but not `3k + 2`.
Formalized here for all integers `n`, with `k ∈ ℤ`.

Source: https://math.stackexchange.com/questions/174543
-/

namespace OMA.S_mse_174543

theorem main : ∀ n : ℤ, (∃ k : ℤ, n ^ 2 = 3 * k ∨ n ^ 2 = 3 * k + 1) ∧ ¬ ∃ k : ℤ, n ^ 2 = 3 * k + 2 := by
  sorry

end OMA.S_mse_174543
