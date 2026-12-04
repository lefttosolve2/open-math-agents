import OMAStatements.S_mo_239649

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hsub : f / g - z = (f - z * g) / g := by
    simpa only [mul_comm g z] using (div_sub' (a := f) (b := z) hg)
  have hg_sq : Complex.normSq g ≠ 0 := (Complex.normSq_pos.mpr hg).ne'
  rw [hsub, Complex.normSq_div, Complex.normSq_div, one_add_div hg_sq,
    div_mul_eq_mul_div₀, div_div_div_cancel_right₀ hg_sq,
    add_comm (Complex.normSq g) (Complex.normSq f)]
