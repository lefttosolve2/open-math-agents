import OMAStatements.S_mo_467642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467642.main := by
  refine ⟨by norm_num [Finset.sum_insert], by decide⟩
