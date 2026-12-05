import OMAStatements.S_mo_53739

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro x hx
  have hz : x + c ≠ 0 := (by linarith : 0 < x + c).ne'
  have h := (hasDerivAt_id x).add_const c
  have h₁ : HasDerivAt (fun y : ℝ => (y+c)⁻¹) (-((x+c)^2)⁻¹) x := by
    simpa only [Function.comp_def, id_eq, mul_one] using (hasDerivAt_inv hz).comp x h
  have h₂ := (h₁.mul h₁).const_sub (0 : ℝ)
  have he : (fun y : ℝ => -((y+c)^2)⁻¹) = fun y => -(y+c)⁻¹ * (y+c)⁻¹ := by
    funext y
    rw [← inv_pow, pow_two, neg_mul]
  refine ⟨h₁, ?_⟩
  rw [he]
  have hd : -(-((x+c)^2)⁻¹ * (x+c)⁻¹ + (x+c)⁻¹ * -((x+c)^2)⁻¹) =
      2*((x+c)⁻¹)^3 := by
    rw [← inv_pow]
    ring
  rw [hd] at h₂
  simpa only [Pi.mul_apply, zero_sub, neg_mul] using h₂
