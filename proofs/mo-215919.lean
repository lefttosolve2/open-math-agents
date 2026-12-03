import OMAStatements.S_mo_215919
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215919.main := by
  refine ⟨by norm_num, ?_⟩
  intro a ha
  interval_cases a <;> decide
