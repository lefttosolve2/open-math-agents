import OMAStatements.S_mo_355416
open OMA.S_mo_355416

theorem OMA.solution : type_of% @OMA.S_mo_355416.main := by
  constructor
  · rintro ⟨i,j⟩; cases i <;> cases j <;> norm_num [gram, l1, p]
  constructor
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    cases i <;> cases j <;> cases k <;> cases l <;> norm_num [gram, l1, p] at *
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, gram, l1, p]