import Mathlib

/-!
# A function with f(x) = f(x+1) need not be bounded

The question asks whether every `f : ℝ → ℝ` with `f(x) = f(x+1)` for all `x` must be bounded (continuity is not assumed).
Formalized here as the answer "no". The witness is `f(x) = 1 / frac(x)` (equal to `0` at integers in Lean).

Source: https://math.stackexchange.com/questions/1004426
-/

namespace OMA.S_mse_1004426

theorem main : ¬ ∀ f : ℝ → ℝ, (∀ x, f x = f (x + 1)) → ∃ M, ∀ x, |f x| ≤ M := by
  sorry

end OMA.S_mse_1004426
