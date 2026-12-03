import OMAStatements.S_mo_364141

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C hC
  have h1 : (∫ r : ℝ in (0 : ℝ)..1, r) = 1 / 2 := by
    norm_num [integral_id]
  have he : (fun ρ : ℝ => (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) =
      (fun ρ : ℝ => ρ ^ 3 / 4) := by
    funext ρ
    rw [integral_id]
    by_cases hρ : ρ = 0
    · simp [hρ]
    · field_simp
      ring
  have h2 : (∫ ρ : ℝ in (0 : ℝ)..1, (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ) = 1 / 16 := by
    rw [he]
    simp [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  rw [h1, h2] at hC
  linarith