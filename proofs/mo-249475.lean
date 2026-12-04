import OMAStatements.S_mo_249475
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by
  dsimp
  have h1 : (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0,0;1,0] +
      !![0,0;1,0] * !![0,1;0,0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0,0;1,0] -
      !![0,0;1,0] * !![0,1;0,0] = !![1,0;0,-1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro h
  have hh := congrFun (congrFun h 1) 1
  norm_num at hh