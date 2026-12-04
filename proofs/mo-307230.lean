import OMAStatements.S_mo_307230

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_307230.main := by
  intro H _ _ K _ u F hF v hv
  rw [← hF v hv]
  have h := K.sub_starProjection_mem_orthogonal u
  have h0 : ⟪u - K.starProjection u, v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal K _).mp h v hv
  rw [inner_sub_left] at h0
  linarith
