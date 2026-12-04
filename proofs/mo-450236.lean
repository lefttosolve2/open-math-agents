import OMAStatements.S_mo_450236

open OMA.S_mo_450236

private theorem tetrahedralDot (i j : Fin 4) :
    dot i j = if i = j then 1 else -1 / 3 := by
  have sqrtMul : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp only [dot, unitVertex, div_mul_div_comm, sqrtMul]
  rw [← Finset.sum_div]
  fin_cases i <;> fin_cases j <;>
    norm_num [vertices, Fin.sum_univ_succ]

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have anglePos : 0 < Real.arccos (-1 / 3) :=
    Real.arccos_pos.mpr (by norm_num)
  refine ⟨?_, one_div_pos.mpr anglePos, ?_⟩
  · intro i
    rw [tetrahedralDot, if_pos rfl]
  · intro i j different
    have pairDot : dot i j = -1 / 3 := by
      simpa only [if_neg different] using tetrahedralDot i j
    refine ⟨pairDot, ?_⟩
    rw [pairDot, radius]
    exact one_div_mul_cancel anglePos.ne'
