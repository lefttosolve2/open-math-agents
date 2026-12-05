import OMAStatements.S_mo_134218
import Mathlib

/-!
The bound holds since exp |x| is at least 1; abs is continuous; and Mathlib
already proves that abs is not differentiable at zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134218.main := by
  refine ⟨fun x => ?_, continuous_abs, not_differentiableAt_abs_zero⟩
  rw [abs_abs]
  exact le_mul_of_one_le_left (abs_nonneg x) (Real.one_le_exp (abs_nonneg x))
