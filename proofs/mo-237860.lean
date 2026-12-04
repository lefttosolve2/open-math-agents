import OMAStatements.S_mo_237860

theorem OMA.solution : type_of% @OMA.S_mo_237860.main := by
  intro a ha
  constructor <;> ext i j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_237860.skew, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]
