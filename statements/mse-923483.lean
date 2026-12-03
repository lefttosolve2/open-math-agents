import Mathlib

/-!
# f(x) = 3^x is not onto

The question asks for a counterexample showing `f(x) = 3^x` is not onto the reals.
Formalized here: `fun x : ℝ => (3 : ℝ) ^ x` is not surjective onto `ℝ`.

Source: https://math.stackexchange.com/questions/923483
-/

namespace OMA.S_mse_923483

theorem main : ¬ Function.Surjective (fun x : ℝ => (3 : ℝ) ^ x) := by
  sorry

end OMA.S_mse_923483
