import Mathlib

/-!
# If ab = b and b² = a in a ring, then ub = bu = a for some unit u

The question: `R` is a ring with identity containing `a, b` with `ab = b` and `b² = a`; prove there is a unit `u ∈ R` with `ub = bu = a`. Take `u = b + 1 − a`. From `b³ = b` one gets `ba = b` and `a² = a`, and then `u² = 1`, `ub = bu = a`.

Source: https://math.stackexchange.com/questions/4328348
-/

namespace OMA.S_mse_4328348

theorem main : ∀ (R : Type) [Ring R] (a b : R), a * b = b → b ^ 2 = a → ∃ u : Rˣ, (u : R) * b = a ∧ b * (u : R) = a := by
  sorry

end OMA.S_mse_4328348
