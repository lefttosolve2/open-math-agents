import OMAStatements.S_mo_238894

open OMA.S_mo_238894

theorem OMA.solution : type_of% @OMA.S_mo_238894.main := by
  intro p hp hp'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · simpa [transition, hij] using sub_nonneg.mpr hp'
    · simpa [transition, hij] using hp
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two, transition]
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_two, transition] <;> ring
  · simp [Fin.sum_univ_two, transition]
    ring
