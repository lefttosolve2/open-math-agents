import Mathlib

/-!
# An idempotent is 0, 1 or a zero divisor

The question: prove that an idempotent element `e` of a ring (`e² = e`) is `0`, `1` or a zero divisor. If `e ≠ 0` and `e ≠ 1`, then `b = 1 − e ≠ 0` and `e b = e − e² = 0`, so `e` is a nonzero zero divisor.

Source: https://math.stackexchange.com/questions/2616990
-/

namespace OMA.S_mse_2616990

theorem main : ∀ (R : Type) [Ring R] (e : R), e * e = e → e = 0 ∨ e = 1 ∨ (e ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ e * b = 0) := by
  sorry

end OMA.S_mse_2616990
