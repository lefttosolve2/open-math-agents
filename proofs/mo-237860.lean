import OMAStatements.S_mo_237860

namespace OMA.P_mo_237860

open OMA.S_mo_237860

theorem solution : type_of% @OMA.S_mo_237860.main := by
  intro a ha
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [skew, ha]
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [skew, ha]

end OMA.P_mo_237860

theorem OMA.solution : type_of% @OMA.S_mo_237860.main :=
  OMA.P_mo_237860.solution
