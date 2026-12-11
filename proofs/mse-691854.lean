import OMAStatements.S_mse_691854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_691854.main := by
  intro K V _ _ _ U
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  exact ⟨(Submodule.prodEquivOfIsCompl U W hW).symm.trans (LinearEquiv.prodCongr (LinearEquiv.refl K U) (Submodule.quotientEquivOfIsCompl U W hW).symm)⟩
