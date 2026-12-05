import Mathlib

/-!
# No f : ℝ → ℝ satisfies f(-n² + 3n + 1) = f(n)² + 1 for all natural n

The question: is there a function `f : ℝ → ℝ` with `f(-n² + 3n + 1) = f(n)² + 1` for every `n ∈ ℕ`? Answer: no (`n = 1` and `n = 3` give `f(3) = f(1)² + 1` and `f(1) = f(3)² + 1`).

Source: https://math.stackexchange.com/questions/341479
-/

namespace OMA.S_mse_341479

theorem main : ¬ ∃ f : ℝ → ℝ, ∀ n : ℕ, f (-((n : ℝ) ^ 2) + 3 * n + 1) = f n ^ 2 + 1 := by
  sorry

end OMA.S_mse_341479
