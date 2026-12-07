import OMAStatements.S_mse_4881575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4881575.main := by
  intro K V _ _ _ U W hUW
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  refine ⟨U ⊔ C, ?_, ?_⟩
  · rw [← sup_assoc, sup_eq_left.mpr hUW, hC.sup_eq_top]
  · rw [inf_comm, sup_inf_assoc_of_le C hUW, inf_comm C W, hC.inf_eq_bot, sup_bot_eq]
