import Mathlib

/-!
# a_(n+1) = a_n + 1/(n+1)^2 is bounded from above

The question asks to prove that the sequence defined by `a_{n+1} = a_n + 1/(n+1)^2` is bounded from above.
Formalized here for a real sequence indexed by the naturals with any value of `a 0`; with `a 0 = 0` it is the post's sequence `a_n = 1 + 1/4 + ⋯ + 1/n^2`.

Source: https://math.stackexchange.com/questions/1265727
-/

namespace OMA.S_mse_1265727

theorem main : ∀ a : ℕ → ℝ, (∀ n : ℕ, a (n + 1) = a n + 1 / ((n : ℝ) + 1) ^ 2) → ∃ M : ℝ, ∀ n : ℕ, a n ≤ M := by
  sorry

end OMA.S_mse_1265727
