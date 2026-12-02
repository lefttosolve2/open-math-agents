import OMAStatements.S_mo_172071

theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  unfold OMA.S_mo_172071.P OMA.S_mo_172071.Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · exact Polynomial.monic_X_sub_C 1
  · norm_num
  · norm_num
  · have hdeg : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ).degree = 2 := by
      compute_degree!
    rw [Polynomial.discr_of_degree_eq_two hdeg]
    norm_num
