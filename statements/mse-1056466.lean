import Mathlib

/-!
# |f(x)| ≤ |x| implies f is continuous at 0

The question asks for a proof that `|f(x)| ≤ |x|` for all `x` makes `f` continuous at `0`.
Formalized here: for `f : ℝ → ℝ` with `|f x| ≤ |x|` for all `x`, `f` is continuous at `0`.

Source: https://math.stackexchange.com/questions/1056466
-/

namespace OMA.S_mse_1056466

theorem main : ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ |x|) → ContinuousAt f 0 := by
  sorry

end OMA.S_mse_1056466
