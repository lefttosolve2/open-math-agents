import OMAStatements.S_mo_364141
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C h
  have h1 : ∀ ρ : ℝ, (∫ r : ℝ in (0:ℝ)..ρ, r) ^ 2 / ρ = ρ ^ 3 / 4 := by
    intro ρ
    rw [integral_id]
    by_cases h0 : ρ = 0
    · simp [h0]
    · field_simp; ring
  simp only [h1] at h
  have h2 : ∫ ρ : ℝ in (0:ℝ)..1, ρ ^ 3 / 4 = 1 / 16 := by
    rw [intervalIntegral.integral_div, integral_pow]; norm_num
  rw [h2, integral_id] at h
  norm_num at h
  linarith
