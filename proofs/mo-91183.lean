import OMAStatements.S_mo_91183
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨![(1,0),(2,0),(2,1)], ![1/3,2/3,2/3], ![1,2,2], 3, 1, ?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Prod.ext_iff] <;> norm_num at hij
  · simp [Fin.sum_univ_three]; norm_num
  · intro i
    fin_cases i <;> simp [OMA.S_mo_91183.column] <;> norm_num
  · simp [OMA.S_mo_91183.loss, OMA.S_mo_91183.column, Fin.sum_univ_three]
  · simp only [OMA.S_mo_91183.loss, OMA.S_mo_91183.column, Fin.sum_univ_three]
    simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    positivity
