import Mathlib

/-!
# Central idempotents make one-sided inverses two-sided

The question asks: in a ring `R` with identity in which every idempotent is central, prove that `ab = 1` implies `ba = 1`.
Formalized here for any ring `R`, with "every idempotent is central" as `∀ e, e * e = e → ∀ x, e * x = x * e`.

Source: https://math.stackexchange.com/questions/2221143
-/

namespace OMA.S_mse_2221143

theorem main : ∀ (R : Type) [Ring R], (∀ e : R, e * e = e → ∀ x : R, e * x = x * e) → ∀ a b : R, a * b = 1 → b * a = 1 := by
  sorry

end OMA.S_mse_2221143
