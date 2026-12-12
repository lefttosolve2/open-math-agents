import OMAStatements.S_mo_357963
import Mathlib

open OMA.S_mo_357963 in
theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  intro n h1 h60
  interval_cases n <;> decide +kernel
