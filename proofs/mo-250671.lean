import OMAStatements.S_mo_250671

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  have h : ((b ^ 2 - 4 * a * c : ℤ) : ZMod 4) = (b : ZMod 4) ^ 2 := by
    push_cast
    have h4 : (4 : ZMod 4) = 0 := by decide
    rw [h4]
    ring
  rw [h]
  generalize (b : ZMod 4) = x
  fin_cases x <;> decide
