import Mathlib

/-!
# n a_n bounded does not imply that the sum of a_n converges

The question asks to prove that `∑ a_n` converges given that `{n a_n}` is bounded.
This is false (take `a_n = 1/n`). Formalized here as the negation of the claim for real sequences indexed by `ℕ`.

Source: https://math.stackexchange.com/questions/1915864
-/

namespace OMA.S_mse_1915864

theorem main : ¬ ∀ a : ℕ → ℝ, (∃ M : ℝ, ∀ n : ℕ, |(n : ℝ) * a n| ≤ M) → Summable a := by
  sorry

end OMA.S_mse_1915864
