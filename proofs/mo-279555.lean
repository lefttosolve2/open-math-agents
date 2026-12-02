import OMAStatements.S_mo_279555

theorem OMA.solution : type_of% @OMA.S_mo_279555.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    constructor
    · intro h
      have h00 : (M * OMA.S_mo_279555.nilpotent K) 0 0 =
          (OMA.S_mo_279555.nilpotent K * M) 0 0 := congrFun (congrFun h 0) 0
      have h01 : (M * OMA.S_mo_279555.nilpotent K) 0 1 =
          (OMA.S_mo_279555.nilpotent K * M) 0 1 := congrFun (congrFun h 0) 1
      simp only [OMA.S_mo_279555.nilpotent, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h00 h01
      refine ⟨(M 0 0, M 0 1), ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [h00.symm, h01]
      · rintro ⟨a, b⟩ hab
        have ha : M 0 0 = a := by simpa using congrFun (congrFun hab 0) 0
        have hb : M 0 1 = b := by simpa using congrFun (congrFun hab 0) 1
        exact Prod.ext ha.symm hb.symm
    · rintro ⟨⟨a, b⟩, rfl, _⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.mul_apply, Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have h0 : ((OMA.S_mo_279555.nilpotent K).mulVec v) 0 = 0 := congrFun h 0
      simp only [OMA.S_mo_279555.nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        zero_mul, zero_add, one_mul] at h0
      refine ⟨v 0, ?_, ?_⟩
      · ext i
        fin_cases i <;> simp [h0]
      · intro a ha
        simpa using (congrFun ha 0).symm
    · rintro ⟨a, rfl, _⟩
      ext i
      fin_cases i <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have h1 : (Matrix.vecMul v (OMA.S_mo_279555.nilpotent K)) 1 = 0 := congrFun h 1
      simp only [OMA.S_mo_279555.nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        mul_zero, add_zero, mul_one] at h1
      refine ⟨v 1, ?_, ?_⟩
      · ext i
        fin_cases i <;> simp [h1]
      · intro a ha
        simpa using (congrFun ha 1).symm
    · rintro ⟨a, rfl, _⟩
      ext i
      fin_cases i <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · norm_num [Matrix.det_fin_two]
