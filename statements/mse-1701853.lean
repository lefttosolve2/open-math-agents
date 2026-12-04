import Mathlib

/-!
# x^3 is not uniformly continuous on ℝ

The question asks to prove that `x^3` is uniformly continuous over `ℝ`; the claim is false, and the answers show it fails.
Formalized here as the negation: `x ↦ x^3` is not uniformly continuous on `ℝ`.

Source: https://math.stackexchange.com/questions/1701853
-/

namespace OMA.S_mse_1701853

theorem main : ¬ UniformContinuous (fun x : ℝ => x ^ 3) := by
  sorry

end OMA.S_mse_1701853
