import OMAStatements.S_mo_450236

open OMA.S_mo_450236

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  have hdot (i j : Fin 4) : dot i j = (∑ k, vertices i k * vertices j k) / 3 := by
    simp only [dot, unitVertex, Finset.sum_div, div_mul_div_comm, hsqrt]
  have hangle : 0 < Real.arccos (-(1 : ℝ) / 3) := Real.arccos_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [hdot, vertices, Fin.sum_univ_succ]
  · exact div_pos one_pos hangle
  · intro i j hij
    have h : dot i j = -1 / 3 := by
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | norm_num [hdot, vertices, Fin.sum_univ_succ]
    refine ⟨h, ?_⟩
    rw [h, radius, one_div, inv_mul_cancel₀ (ne_of_gt hangle)]
