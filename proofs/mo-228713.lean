import OMAStatements.S_mo_228713

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f hf x hx
  have h2 : f 2 = f 1 := hf 1
  have h4 : f 4 = f 2 := hf 2
  have h3 : f 3 = f 4 := hf 4
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · exact h2
  · exact h3.trans (h4.trans h2)
  · exact h4.trans h2
