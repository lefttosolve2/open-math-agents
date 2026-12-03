import Mathlib

/-!
# The zero polynomial is the only polynomial vanishing on all of C

The question asks whether the zero polynomial is the only polynomial that vanishes at every point of `ℂ`.
Formalized here: a complex polynomial that evaluates to `0` everywhere is `0`.

Source: https://math.stackexchange.com/questions/1111285
-/

namespace OMA.S_mse_1111285

theorem main : ∀ p : Polynomial ℂ, (∀ x : ℂ, p.eval x = 0) → p = 0 := by
  sorry

end OMA.S_mse_1111285
