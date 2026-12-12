import OMAStatements.S_mo_279555

theorem OMA.solution : type_of% @OMA.S_mo_279555.main := by
  intro K _
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro M
    constructor
    · intro h
      have h00 := congr_fun (congr_fun h 0) 0
      have h10 := congr_fun (congr_fun h 1) 1
      have h01 := congr_fun (congr_fun h 0) 1
      simp only [OMA.S_mo_279555.nilpotent, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, mul_one, zero_mul, one_mul, zero_add, add_zero] at h00 h10 h01
      refine ⟨(M 0 0, M 0 1), ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp
        · exact h00.symm
        · exact h01.symm
      · rintro ⟨a, b⟩ hab
        have h1 : M 0 0 = a := by simpa using congr_fun (congr_fun hab 0) 0
        have h2 : M 0 1 = b := by simpa using congr_fun (congr_fun hab 0) 1
        exact Prod.ext h1.symm h2.symm
    · rintro ⟨⟨a, b⟩, rfl, _⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.mul_apply, Fin.sum_univ_two]
  · intro v
    constructor
    · intro hv
      have hv0 := congr_fun hv 0
      simp only [OMA.S_mo_279555.nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, one_mul, zero_add, Pi.zero_apply] at hv0
      refine ⟨v 0, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [hv0]
      · intro a ha
        have h := congr_fun ha 0
        simpa using h.symm
    · rintro ⟨a, rfl, _⟩
      ext i
      fin_cases i <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro v
    constructor
    · intro hv
      have hv1 := congr_fun hv 1
      simp only [OMA.S_mo_279555.nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, mul_one, add_zero, Pi.zero_apply] at hv1
      refine ⟨v 1, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [hv1]
      · intro a ha
        have h := congr_fun ha 1
        simpa using h.symm
    · rintro ⟨a, rfl, _⟩
      ext i
      fin_cases i <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
