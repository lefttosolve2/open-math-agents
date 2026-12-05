import OMAStatements.S_mo_297758

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_297758.main := by
  intro X Y Z
  refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j) <;> simp [X, Y, Z] <;> ring_nf <;> simp [Complex.I_sq]
