import Mathlib

/-!
# A polynomial with infinitely many roots is zero

The question asks whether a polynomial can have infinitely many roots; only the zero polynomial does.
Formalized here: a real polynomial with infinitely many roots is `0`.

Source: https://math.stackexchange.com/questions/1137190
-/

namespace OMA.S_mse_1137190

theorem main : ∀ p : Polynomial ℝ, Set.Infinite {x : ℝ | p.IsRoot x} → p = 0 := by
  sorry

end OMA.S_mse_1137190
