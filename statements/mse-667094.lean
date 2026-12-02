import Mathlib

/-!
# N is not a vector space over R

The question asks for a proof that `ℕ` is not a vector space over `ℝ`.
Formalized here: there is no `Module ℝ ℕ` structure on the additive monoid `ℕ`.

Source: https://math.stackexchange.com/questions/667094
-/

namespace OMA.S_mse_667094

theorem main : IsEmpty (Module ℝ ℕ) := by
  sorry

end OMA.S_mse_667094
