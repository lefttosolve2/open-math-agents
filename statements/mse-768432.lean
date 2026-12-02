import Mathlib

/-!
# cos 36° > tan 36°

The question asks how to prove that `cos 36° > tan 36°`.
Formalized here: with `36° = π / 5`, `Real.cos (π / 5) > Real.tan (π / 5)`.

Source: https://math.stackexchange.com/questions/768432
-/

namespace OMA.S_mse_768432

theorem main : Real.cos (Real.pi / 5) > Real.tan (Real.pi / 5) := by
  sorry

end OMA.S_mse_768432
