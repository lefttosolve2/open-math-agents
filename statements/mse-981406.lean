import Mathlib

/-!
# If x^3 = 7 then x is irrational

The question asks for a proof that a real number `x` with `x^3 = 7` is irrational.
Formalized here: for a real `x` with `x ^ 3 = 7`, `Irrational x`.

Source: https://math.stackexchange.com/questions/981406
-/

namespace OMA.S_mse_981406

theorem main : ∀ x : ℝ, x ^ 3 = 7 → Irrational x := by
  sorry

end OMA.S_mse_981406
