import Mathlib

/-!
# f(x) = (x+2, x-3) is injective but not surjective

The question asks whether `f : R → R × R`, `f(x) = (x+2, x-3)` is injective and surjective.
Formalized here: `f` is injective and not surjective.

Source: https://math.stackexchange.com/questions/2359408
-/

namespace OMA.S_mse_2359408

theorem main : Function.Injective (fun x : ℝ => (x + 2, x - 3)) ∧ ¬ Function.Surjective (fun x : ℝ => (x + 2, x - 3)) := by
  sorry

end OMA.S_mse_2359408
