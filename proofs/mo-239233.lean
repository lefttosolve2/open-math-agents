import OMAStatements.S_mo_239233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro r hr
  constructor
  · nlinarith [hr]
  · ring
