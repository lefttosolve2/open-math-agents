import OMAStatements.S_mse_5102549

open OMA.S_mse_5102549

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hcont hper r hr hlb
  let g : ℝ → ℝ := fun t => rho (t + Real.pi / 2) - rho t
  have hg : Continuous g := (hcont.comp (continuous_id.add continuous_const)).sub hcont
  have h0 : g (Real.pi / 2) = -g 0 := by
    dsimp [g]
    have h1 : Real.pi / 2 + Real.pi / 2 = 0 + Real.pi := by ring
    rw [h1, hper 0, zero_add]
    ring
  have ⟨t, _, ht⟩ : ∃ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), g t = 0 := by
    have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    by_cases hle : g 0 ≤ 0
    · exact intermediate_value_Icc hpi hg.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' hpi hg.continuousOn ⟨by linarith, by linarith⟩
  have hρ : rho (t + Real.pi / 2) = rho t := sub_eq_zero.mp ht
  have hq : ∀ u, rho (u + Real.pi / 2) = rho u →
      point rho (u + Real.pi / 2) = quarterTurn (point rho u) := by
    intro u hu
    simp only [point, quarterTurn, hu, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ext <;> ring
  have h2 : t + Real.pi = (t + Real.pi / 2) + Real.pi / 2 := by ring
  have h3 : t + 3 * Real.pi / 2 = (t + Real.pi) + Real.pi / 2 := by ring
  have hρ3 : rho (t + 3 * Real.pi / 2) = rho t := by
    have h4 : t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi := by ring
    rw [h4, hper, hρ]
  refine ⟨t, hq t hρ, ?_, ?_, ?_⟩
  · rw [h2]; exact hq _ (by rw [← h2, hper, hρ])
  · rw [h3]; exact hq _ (by rw [← h3, hρ3, hper])
  · rw [hq t hρ]
    simp only [sqDist, point, quarterTurn]
    have hcalc :
        (rho t * Real.cos t - -(rho t * Real.sin t)) ^ 2 +
          (rho t * Real.sin t - rho t * Real.cos t) ^ 2 =
        2 * rho t ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [hcalc, Real.sin_sq_add_cos_sq, mul_one]
    nlinarith [hlb t]
