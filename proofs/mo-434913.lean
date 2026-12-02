import OMAStatements.S_mo_434913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434913.main := by
  intro α _ h
  obtain ⟨m, hm⟩ := zorn_le (fun c hc => h c hc)
  exact ⟨m, hm⟩
