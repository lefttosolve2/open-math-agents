import Mathlib

/-!
# The sequence (n+1)/n! is decreasing after the second term

The question asks to prove that `a_n = (n + 1) / n!` is decreasing after the second term.
Formalized here as `a_{n+1} < a_n` for every `n ≥ 1`, which covers every term from the second on.

Source: https://math.stackexchange.com/questions/512418
-/

namespace OMA.S_mse_512418

theorem main : ∀ n : ℕ, 1 ≤ n → (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1).factorial : ℝ) < ((n : ℝ) + 1) / (n.factorial : ℝ) := by
  sorry

end OMA.S_mse_512418
