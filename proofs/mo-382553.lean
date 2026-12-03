import OMAStatements.S_mo_382553

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  refine ⟨by simp [Metric.mem_ball, hr], (r : ℂ), -(r : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  · simp [Metric.mem_sphere, abs_of_pos hr]
  · simp [Metric.mem_sphere, abs_of_pos hr]
  · intro u hu
    rw [Metric.mem_sphere] at hu
    rw [dist_comm (0 : ℂ) (r : ℂ), dist_comm (0 : ℂ) u, hu]
    simp [abs_of_pos hr]
  · intro u hu
    rw [Metric.mem_sphere] at hu
    rw [dist_comm (0 : ℂ) (-(r : ℂ)), dist_comm (0 : ℂ) u, hu]
    simp [abs_of_pos hr]
