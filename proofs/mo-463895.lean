import OMAStatements.S_mo_463895

open OMA.S_mo_463895 in
theorem OMA.solution : type_of% @OMA.S_mo_463895.main := fun q =>
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [M, sq],
   fun a b h => ⟨by simpa [M] using congr_fun₂ h 0 0, by simpa [M] using congr_fun₂ h 0 1⟩⟩
