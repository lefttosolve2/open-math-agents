import OMAStatements.S_mo_485603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485603.main := by
  intro f hf hb
  obtain ⟨C, hC⟩ := hb
  exact hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩)
