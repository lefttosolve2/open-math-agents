import OMAStatements.S_mo_279555

open OMA.S_mo_279555

theorem OMA.solution : type_of% @OMA.S_mo_279555.main := by
  intro K _
  refine ⟨?_,?_,?_,by norm_num [Matrix.det_fin_two]⟩
  · intro M
    constructor
    · intro h
      have h10 : M 1 0 = 0 := by
        have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) h
        simpa [nilpotent,Matrix.mul_apply,Fin.sum_univ_two] using e.symm
      have h11 : M 0 0 = M 1 1 := by
        have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) h
        simpa [nilpotent,Matrix.mul_apply,Fin.sum_univ_two] using e
      have he : M = !![M 0 0,M 0 1;0,M 0 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h10,h11]
      refine ⟨(M 0 0,M 0 1),he,?_⟩
      intro p hp
      exact Prod.ext
        (by simpa using (congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) hp).symm)
        (by simpa using (congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hp).symm)
    · rintro ⟨p,rfl,_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [nilpotent,Matrix.mul_apply,Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have h₁ : v 1 = 0 := by
        simpa [nilpotent,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun h 0
      refine ⟨v 0,?_,?_⟩
      · funext i
        fin_cases i <;> simp [h₁]
      · intro a ha
        simpa using (congrFun ha 0).symm
    · rintro ⟨a,rfl,_⟩
      funext i
      fin_cases i <;> simp [nilpotent,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have h₀ : v 0 = 0 := by
        simpa [nilpotent,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using congrFun h 1
      refine ⟨v 1,?_,?_⟩
      · funext i
        fin_cases i <;> simp [h₀]
      · intro a ha
        simpa using (congrFun ha 1).symm
    · rintro ⟨a,rfl,_⟩
      funext i
      fin_cases i <;> simp [nilpotent,Matrix.vecMul,dotProduct,Fin.sum_univ_two]