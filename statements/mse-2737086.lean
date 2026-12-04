import Mathlib

/-!
# The series of (e^n + a n) / e^(3n) converges

The question asks to show that `∑_{n≥1} (e^n + a n) / e^{3n}` converges for every `a > 0`.
Formalized as summability over the reals of the terms for `n ∈ ℕ` (the term at `n = 0` does not affect convergence).

Source: https://math.stackexchange.com/questions/2737086
-/

namespace OMA.S_mse_2737086

theorem main : ∀ a : ℝ, 0 < a → Summable (fun n : ℕ => (Real.exp n + a * n) / Real.exp (3 * n)) := by
  sorry

end OMA.S_mse_2737086
