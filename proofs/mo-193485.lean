import OMAStatements.S_mo_193485

open OMA.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  constructor
  · intro c r hr h
    have h₀ := abs_lt.mp h.1
    have h₁ := abs_lt.mp h.2
    linarith
  · intro r hr
    refine ⟨0, 1, ?_, ?_⟩ <;> simpa using hr
