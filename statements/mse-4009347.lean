import Mathlib

/-!
# a_{n+1} = a_n + 1/a_n with a_1 > 0 is unbounded

The question: with `a_1 > 0` and `a_{n+1} = a_n + 1/a_n`, is the sequence bounded? Answer: no, it is unbounded. The sequence is indexed from `0` here, so `a 0` plays the role of `a_1`.

Source: https://math.stackexchange.com/questions/4009347
-/

namespace OMA.S_mse_4009347

theorem main : ∀ a : ℕ → ℝ, 0 < a 0 → (∀ n, a (n + 1) = a n + 1 / a n) → ¬ ∃ M : ℝ, ∀ n, a n ≤ M := by
  sorry

end OMA.S_mse_4009347
