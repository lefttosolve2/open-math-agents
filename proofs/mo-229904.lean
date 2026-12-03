import OMAStatements.S_mo_229904

open OMA.S_mo_229904 in
theorem OMA.solution : type_of% @OMA.S_mo_229904.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := congrFun (congrFun (h 1 1 0 (by norm_num)) 0) 1
    simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] at h1
  · intro a b c hac
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] <;> (try field_simp) <;> ring
