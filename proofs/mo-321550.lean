import OMAStatements.S_mo_321550
import Mathlib

-- Liouville: a bounded entire function is constant
-- (Differentiable.apply_eq_apply_of_bounded).

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  rintro f hf ⟨C, hC⟩ z w
  apply hf.apply_eq_apply_of_bounded
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC x
