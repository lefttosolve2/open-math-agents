import OMAStatements.S_mo_350227
import Mathlib

/-!
The constant is only required to be nonnegative, so `C = 0` works: the left side is then zero
and the right side is a norm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350227.main := by
  intro E _ _ _ M m _ _ _
  refine ⟨0, le_refl 0, ?_⟩
  intro x _ y _ nx ny _ _
  rw [zero_mul, zero_mul]
  exact norm_nonneg _
