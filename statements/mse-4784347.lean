import Mathlib

/-!
# a^6 - a^5 + a^4 - a^3 + 1 > 0

The question asks for a proof that `a^6 - a^5 + a^4 - a^3 + 1 > 0`.
Formalized here: the inequality for every real `a`.

Source: https://math.stackexchange.com/questions/4784347
-/

namespace OMA.S_mse_4784347

theorem main : ∀ a : ℝ, 0 < a ^ 6 - a ^ 5 + a ^ 4 - a ^ 3 + 1 := by
  sorry

end OMA.S_mse_4784347
