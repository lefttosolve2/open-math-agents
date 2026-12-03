import OMAStatements.S_mo_321550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  intro f hf hC z w
  obtain ⟨C, hC⟩ := hC
  refine hf.apply_eq_apply_of_bounded ?_ z w
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC x
