import OMAStatements.S_mo_427329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427329.main := by
  intro f hf _ _ _ _ p
  exact (hf.contDiffAt (x := p)).analyticAt