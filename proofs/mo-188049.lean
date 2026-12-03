import OMAStatements.S_mo_188049

namespace OMA.P_mo_188049

open OMA.S_mo_188049

theorem solution : ∀ a : ℝ, Matrix.transpose (R a) * R a = 1 := by
  intro a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · have := Real.cos_sq_add_sin_sq a; linarith
  · ring
  · ring
  · have := Real.sin_sq_add_cos_sq a; linarith

end OMA.P_mo_188049

theorem OMA.solution : type_of% @OMA.S_mo_188049.main := OMA.P_mo_188049.solution
