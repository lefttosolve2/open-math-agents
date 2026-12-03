import OMAStatements.S_mo_450236

open OMA.S_mo_450236

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hp : 0 < Real.arccos (-1/3) := Real.arccos_pos.mpr (by norm_num)
  have diag (i : Fin 4) : dot i i = 1 := by
    fin_cases i <;> simp [dot, unitVertex, vertices, Fin.sum_univ_three, div_mul_div_comm, ← pow_two, div_pow, hs] <;> norm_num
  have off (i j : Fin 4) (h : i ≠ j) : dot i j = -1/3 := by
    fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | simp [dot, unitVertex, vertices, Fin.sum_univ_three, div_mul_div_comm, ← pow_two, div_pow, hs] <;> norm_num
  refine ⟨diag, one_div_pos.mpr hp, ?_⟩
  intro i j hij
  refine ⟨off i j hij, ?_⟩
  rw [off i j hij, radius, one_div, inv_mul_cancel₀ hp.ne']
