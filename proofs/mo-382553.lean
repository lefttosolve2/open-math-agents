import OMAStatements.S_mo_382553

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  refine ⟨by simpa using hr, (r : ℂ), -(r : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  · simp [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  · simp [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  · intro u hu
    rw [Metric.mem_sphere] at hu
    rw [dist_comm 0 u, hu, dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  · intro u hu
    rw [Metric.mem_sphere] at hu
    rw [dist_comm 0 u, hu, dist_zero_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
