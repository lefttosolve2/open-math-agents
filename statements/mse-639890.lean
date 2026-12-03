import Mathlib

/-!
# cos(A-B) + cos(B-C) + cos(C-A) ≥ -3/2

The question asks to show that the minimum value of `cos(A-B) + cos(B-C) + cos(C-A)` is `-3/2`.
Formalized here as the lower bound for all real `A B C`.

Source: https://math.stackexchange.com/questions/639890
-/

namespace OMA.S_mse_639890

theorem main : ∀ A B C : ℝ, Real.cos (A - B) + Real.cos (B - C) + Real.cos (C - A) ≥ -3 / 2 := by
  sorry

end OMA.S_mse_639890
