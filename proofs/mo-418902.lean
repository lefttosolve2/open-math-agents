import OMAStatements.S_mo_418902
import Mathlib
open OMA.S_mo_418902 in
theorem OMA.solution : type_of% @OMA.S_mo_418902.main := by
  intro G V _ _ _ _ rho
  constructor
  · intro h W _ hW; exact h W hW
  · intro h W hW; exact h W (Submodule.closed_of_finiteDimensional W) hW
