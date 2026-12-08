import Mathlib

/-!
# A ring satisfies (a + b)(a − b) = a² − b² for all a, b iff it is commutative

The question: for a ring `R`, show that `(a + b)(a − b) = a² − b²` for all `a, b ∈ R` if and only if `R` is commutative. Expanding, `(a + b)(a − b) = a² − ab + ba − b²`, so the identity holds exactly when `ba − ab = 0`. Rings here have a unit, as in Mathlib; the argument does not use it.

Source: https://math.stackexchange.com/questions/799197
-/

namespace OMA.S_mse_799197

theorem main : ∀ (R : Type*) [Ring R], (∀ a b : R, (a + b) * (a - b) = a ^ 2 - b ^ 2) ↔ ∀ a b : R, a * b = b * a := by
  sorry

end OMA.S_mse_799197
