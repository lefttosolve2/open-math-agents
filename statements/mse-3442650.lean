import Mathlib

/-!
# (√x − √a)/(x − a) has a limit at a, for a > 0

The question: prove that `f(x) = (√x − √a)/(x − a)` has a limit at `a`. Here `a > 0` and the limit is taken over `x ≠ a`. For `x > 0`, `x ≠ a`, `f(x) = 1/(√x + √a)`, which is continuous at `a`; the limit is `1/(2√a)`.

Source: https://math.stackexchange.com/questions/3442650
-/

namespace OMA.S_mse_3442650

theorem main : ∀ a : ℝ, 0 < a → ∃ L : ℝ, Filter.Tendsto (fun x : ℝ => (Real.sqrt x - Real.sqrt a) / (x - a)) (nhdsWithin a {a}ᶜ) (nhds L) := by
  sorry

end OMA.S_mse_3442650
