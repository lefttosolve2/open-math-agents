import OMAStatements.S_mo_98704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_98704.main := by
  refine ⟨!![1, 0; 0, Complex.I], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply]
  · intro h
    have h1 := congrFun (congrFun h (0, 1)) (0, 1)
    simp [OMA.S_mo_98704.averaged, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply] at h1
