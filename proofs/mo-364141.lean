import OMAStatements.S_mo_364141

open OMA.S_mo_364141

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C h
  have h_id (ρ : ℝ) : (∫ r : ℝ in 0..ρ, r) = ρ ^ 2 / 2 := by
    rw [integral_id]
    ring
  have h_integrand (ρ : ℝ) : (ρ ^ 2 / 2) ^ 2 / ρ = ρ ^ 3 / 4 := by
    by_cases hρ : ρ = 0
    · simp [hρ]
    · field_simp
      ring
  have h_outer :
      (∫ ρ : ℝ in 0..1, (ρ ^ 2 / 2) ^ 2 / ρ) = (1 : ℝ) / 16 := by
    simp_rw [h_integrand]
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
  simp_rw [h_id] at h
  rw [h_outer] at h
  norm_num at h
  linarith
