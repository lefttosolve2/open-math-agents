import OMAStatements.S_mo_418902
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_418902.main := by
  intro G V _ _ _ _ rho
  exact ⟨fun h W _ hW => h W hW, fun h W hW => h W W.closed_of_finiteDimensional hW⟩
