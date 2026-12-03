import OMAStatements.S_mo_419667

theorem OMA.solution : type_of% @OMA.S_mo_419667.main := by
  intro u v h₁ h₄
  have hs : Real.sqrt 4 = 2 := by rw [← Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)]; norm_num
  norm_num [hs] at h₁ h₄
  have he : u^2 = 0 := by linarith
  exact ⟨sq_eq_zero_iff.mp he,by linarith⟩
