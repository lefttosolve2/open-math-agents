import OMAStatements.S_mo_238894

open OMA.S_mo_238894 in
theorem OMA.solution : type_of% @OMA.S_mo_238894.main := by
  intro p hp hp'
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
  · unfold transition
    split_ifs <;> linarith
  · fin_cases i <;> simp [Fin.sum_univ_two, transition]
  · fin_cases j <;> simp [Fin.sum_univ_two, transition] <;> ring
  · simp [Fin.sum_univ_two, transition]
    ring
