import OMAStatements.S_mo_250671

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  have h : ∀ b : ZMod 4, b ^ 2 = 0 ∨ b ^ 2 = 1 := by decide +kernel
  intro a b c
  have h4 : (4 : ZMod 4) = 0 := by decide +kernel
  simpa [h4] using h (b : ZMod 4)