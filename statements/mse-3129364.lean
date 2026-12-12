import Mathlib

/-!
# floor(a) + floor(a + 1/2) = floor(2a)

The question asks to prove `floor(a) + floor(a + 0.5) = floor(2a)` for every real `a`.
Formalized here with the integer floor on the reals.

Source: https://math.stackexchange.com/questions/3129364
-/

namespace OMA.S_mse_3129364

theorem main : ∀ a : ℝ, ⌊a⌋ + ⌊a + 1 / 2⌋ = ⌊2 * a⌋ := by
  sorry

end OMA.S_mse_3129364
