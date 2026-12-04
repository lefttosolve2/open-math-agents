import OMAStatements.S_mo_228713

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f hf x hx
  have h2 : f 2 = f 1 := hf 1
  have h4 : f 4 = f 2 := hf 2
  have h3 : f 3 = f 4 := hf 4
  have hx' : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by revert x hx; decide
  rcases hx' with rfl | rfl | rfl | rfl
  · rfl
  · exact h2
  · rw [h3, h4, h2]
  · rw [h4, h2]
