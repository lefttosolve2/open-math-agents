import OMAStatements.S_mo_378415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378415.main := by
  refine ⟨by norm_num, ?_⟩
  intro n h1 h2
  interval_cases n <;> decide
