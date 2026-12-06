import Mathlib

/-!
# If a is a unit, then ax = b has a unique solution

The question: if `R` is a ring with identity and `a` is a unit, prove that `ax = b` has a unique solution in `R`. The solution is `x = a⁻¹b`; if `ay = b`, then `y = a⁻¹(ay) = a⁻¹b`.

Source: https://math.stackexchange.com/questions/1342570
-/

namespace OMA.S_mse_1342570

theorem main : ∀ (R : Type) [Ring R] (a b : R), IsUnit a → ∃! x : R, a * x = b := by
  sorry

end OMA.S_mse_1342570
