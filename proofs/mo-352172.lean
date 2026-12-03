import OMAStatements.S_mo_352172

theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  have hlin (c u : ℝ) : HasDerivAt (fun z : ℝ => c * z) c u := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul c
  refine ⟨?_, ?_, ?_, by ring⟩
  · exact ((hasDerivAt_const t (x ^ 3)).sub ((hlin 3 t).mul_const x)).congr_deriv (by ring)
  · exact (((hasDerivAt_id x).pow 3).sub (hlin (3 * t) x)).congr_deriv (by norm_num)
  · exact ((((hasDerivAt_id x).pow 2).const_mul 3).sub
      (hasDerivAt_const x (3 * t))).congr_deriv (by norm_num; ring)
