import OMAStatements.S_mo_237860

theorem OMA.solution : type_of% @OMA.S_mo_237860.main := by
  intro a ha
  constructor <;> apply Matrix.ext <;> intro i j <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_237860.skew, Matrix.one_apply, ha, mul_comm]
