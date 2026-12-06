import OMAStatements.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  refine ⟨fun c r hr h => ?_, fun r hr => ⟨0, 1, by simpa, by simpa⟩⟩
  have h1 : |0 - c| < r := h.1
  have h2 : |1 - c| < r := h.2
  linarith [abs_le.mp h1.le, abs_le.mp h2.le]
