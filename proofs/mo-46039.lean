import OMAStatements.S_mo_46039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_46039.main := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  unfold OMA.S_mo_46039.onE OMA.S_mo_46039.iMap
  decide +kernel
