import Mathlib

/-!
# In a finite ring every nonzero element is a unit or a zero divisor

The question: in a finite ring `R` with unity, every nonzero element is a unit or a zero divisor. The ring need not be commutative, so "zero divisor" is read two-sided: there is a nonzero `b` with `a * b = 0` or with `b * a = 0`. If neither holds, left and right multiplication by `a` are injective, hence surjective on the finite ring, giving a right and a left inverse, which agree.

Source: https://math.stackexchange.com/questions/60969
-/

namespace OMA.S_mse_60969

theorem main : ∀ (R : Type) [Ring R] [Finite R] (a : R), a ≠ 0 → IsUnit a ∨ (∃ b : R, b ≠ 0 ∧ a * b = 0) ∨ (∃ b : R, b ≠ 0 ∧ b * a = 0) := by
  sorry

end OMA.S_mse_60969
