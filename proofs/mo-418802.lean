import OMAStatements.S_mo_418802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F hF
  haveI := hF
  exact Ultrafilter.exists_le F
