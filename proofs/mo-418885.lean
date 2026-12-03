import OMAStatements.S_mo_418885

theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hr : 0 < r := lt_trans hd hdr
  have hdiv : HasDerivAt (fun s : ℝ => s / d) (1 / d) r :=
    (hasDerivAt_id r).div_const d
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s / d)) ((1 / d) / (r / d)) r :=
    hdiv.log (div_pos hr hd).ne'
  have hres : HasDerivAt (fun s : ℝ => Real.log (s / d) / (2 * Real.pi))
      (((1 / d) / (r / d)) / (2 * Real.pi)) r :=
    hlog.div_const (2 * Real.pi)
  convert hres using 1
  field_simp [hd.ne', hr.ne', Real.pi_ne_zero]
