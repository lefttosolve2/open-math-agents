import Mathlib

/-!
# |a · conj(b)| ≤ |a|² + |b|² for complex numbers

The question asks to prove `|a b̄| ≤ |a|² + |b|²` for complex `a, b`.
Formalized here with the norm on `ℂ`.

Source: https://math.stackexchange.com/questions/869063
-/

namespace OMA.S_mse_869063

theorem main : ∀ a b : ℂ, ‖a * (starRingEnd ℂ) b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  sorry

end OMA.S_mse_869063
