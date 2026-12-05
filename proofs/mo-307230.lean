import OMAStatements.S_mo_307230

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_307230.main := by
  intro H _ _ K _ u F hF v hv
  have horth : ⟪u - K.starProjection u, v⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hv (K.sub_starProjection_mem_orthogonal u)
  rw [inner_sub_left] at horth
  have heq : ⟪K.starProjection u, v⟫_ℝ = ⟪u, v⟫_ℝ := by linarith
  rw [heq, hF v hv]
