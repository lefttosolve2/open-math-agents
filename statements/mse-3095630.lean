import Mathlib

/-!
# sqrt b - sqrt a < sqrt (b - a)

The question asks for a proof that `√b - √a < √(b - a)`.
Formalized here: for reals `0 < a < b`.

Source: https://math.stackexchange.com/questions/3095630
-/

namespace OMA.S_mse_3095630

theorem main : ∀ a b : ℝ, 0 < a → a < b → Real.sqrt b - Real.sqrt a < Real.sqrt (b - a) := by
  sorry

end OMA.S_mse_3095630
