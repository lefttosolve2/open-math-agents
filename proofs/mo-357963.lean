import OMAStatements.S_mo_357963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro n hlo hhi
  interval_cases n <;> decide +kernel
