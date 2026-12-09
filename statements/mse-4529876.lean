import Mathlib

/-!
# floor(sqrt 2 z) - sqrt 2 z can be made arbitrarily close to 0

The question asks to show that `-√2 z + ⌊√2 z⌋` can be made arbitrarily close to `0` by the choice of the integer `z`.
Formalized here as: for every `ε > 0` there is an integer `z` with `|-√2 z + ⌊√2 z⌋| < ε`.

Source: https://math.stackexchange.com/questions/4529876
-/

namespace OMA.S_mse_4529876

theorem main : ∀ ε : ℝ, 0 < ε → ∃ z : ℤ, |-(Real.sqrt 2 * z) + (⌊Real.sqrt 2 * z⌋ : ℝ)| < ε := by
  sorry

end OMA.S_mse_4529876
