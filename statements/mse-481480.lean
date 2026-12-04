import Mathlib

/-!
# The function exp(-1/x) glued to 0 is smooth but not real analytic

The question takes `f(x) = 0` for `x ≤ 0` and `f(x) = exp(-1/x)` for `x > 0`, the canonical smooth function that is not real analytic, and asks for a proof that `f` is smooth.
Formalized here as both halves of the title: `f` is `C^∞` on `ℝ`, and `f` is not analytic at `0`.

Source: https://math.stackexchange.com/questions/481480
-/

namespace OMA.S_mse_481480

theorem main : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => if x ≤ 0 then 0 else Real.exp (-1 / x)) ∧ ¬ AnalyticAt ℝ (fun x : ℝ => if x ≤ 0 then 0 else Real.exp (-1 / x)) 0 := by
  sorry

end OMA.S_mse_481480
