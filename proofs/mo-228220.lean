import OMAStatements.S_mo_228220
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228220.main := by
  intro n hn
  simp only [Finset.mem_range] at hn
  interval_cases n <;> decide +kernel
