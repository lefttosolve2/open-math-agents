import OMAStatements.S_mo_279555

open OMA.S_mo_279555

theorem OMA.solution : type_of% @OMA.S_mo_279555.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    constructor
    · intro h
      have h10 : M 1 0 = 0 := by
        have h' := congrFun (congrFun h 1) 1
        simpa [nilpotent, Matrix.mul_apply, Fin.sum_univ_two] using h'
      have h00 : M 0 0 = M 1 1 := by
        have h' := congrFun (congrFun h 0) 1
        simpa [nilpotent, Matrix.mul_apply, Fin.sum_univ_two] using h'
      refine ⟨(M 0 0, M 0 1), ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [h10, h00]
      · intro q hq
        apply Prod.ext
        · have hq00 := congrFun (congrFun hq 0) 0
          simpa using hq00.symm
        · have hq01 := congrFun (congrFun hq 0) 1
          simpa using hq01.symm
    · rintro ⟨p, hp, _⟩
      rw [hp]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [nilpotent, Matrix.mul_apply, Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have hv1 : v 1 = 0 := by
        have h' := congrFun h 0
        simpa [nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h'
      refine ⟨v 0, ?_, ?_⟩
      · ext i
        fin_cases i <;> simp [hv1]
      · intro a ha
        have h' := congrFun ha 0
        simpa using h'.symm
    · rintro ⟨a, ha, _⟩
      rw [ha]
      ext i
      fin_cases i <;>
        simp [nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have hv0 : v 0 = 0 := by
        have h' := congrFun h 1
        simpa [nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h'
      refine ⟨v 1, ?_, ?_⟩
      · ext i
        fin_cases i <;> simp [hv0]
      · intro a ha
        have h' := congrFun ha 1
        simpa using h'.symm
    · rintro ⟨a, ha, _⟩
      rw [ha]
      ext i
      fin_cases i <;>
        simp [nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · norm_num [Matrix.det_fin_two]
