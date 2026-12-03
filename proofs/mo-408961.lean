import OMAStatements.S_mo_408961
import Mathlib

-- Credit: @Oceanswave

/-!
Pointwise monotonicity of `t ↦ t ^ a` for `a > 0` shows that replacing each divisor count
`d(n)` by `max d(n) ((log n) ^ (2 log 2))` cannot decrease any summand, preserving the
given lower bound on the sum over `A`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408961.main := by
  intro _ _ a _ _ _ _ ha _ _ _ hbound
  exact hbound.trans <| Finset.sum_le_sum fun _ _ =>
    Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) ha.le
