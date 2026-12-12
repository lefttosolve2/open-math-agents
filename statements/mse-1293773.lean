import Mathlib

/-!
# Rescaling the argument of a function with a limit at 0

The question asks for a proof that if `f` has limit `L` at `0` and `a > 0`, then `g(x) = f(ax)` has limit `L` at `0`.
Formalized here: with `Tendsto f (nhds 0) (nhds L)`, the function `x ↦ f (a * x)` tends to `L` at `0`.

Source: https://math.stackexchange.com/questions/1293773
-/

namespace OMA.S_mse_1293773

theorem main : ∀ (f : ℝ → ℝ) (L a : ℝ), 0 < a → Filter.Tendsto f (nhds 0) (nhds L) → Filter.Tendsto (fun x => f (a * x)) (nhds 0) (nhds L) := by
  sorry

end OMA.S_mse_1293773
