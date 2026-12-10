import OMAStatements.S_mse_5102549
import Mathlib

open OMA.S_mse_5102549 in
theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hc hper r hr hlow
  set h : ℝ → ℝ := fun t => rho (t + Real.pi / 2) - rho t with hh
  have hcont : Continuous h := (hc.comp (continuous_id.add continuous_const)).sub hc
  have hanti : h (Real.pi / 2) = - h 0 := by
    simp only [hh, zero_add]
    rw [show Real.pi / 2 + Real.pi / 2 = 0 + Real.pi by ring, hper 0]
    ring
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), h t = 0 := by
    rcases le_total (h 0) 0 with h0 | h0
    · have := intermediate_value_Icc hpi hcont.continuousOn
      exact this ⟨h0, by rw [hanti]; linarith⟩
    · have := intermediate_value_Icc' hpi hcont.continuousOn
      exact this ⟨by rw [hanti]; linarith, h0⟩
  have e1 : rho (t + Real.pi / 2) = rho t := by simp only [hh] at ht; linarith
  have e2 : rho (t + Real.pi) = rho t := hper t
  have e3 : rho (t + 3 * Real.pi / 2) = rho t := by
    rw [show t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi by ring, hper, e1]
  have c3 : Real.cos (t + 3 * Real.pi / 2) = Real.sin t := by
    rw [show t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi by ring, Real.cos_add_pi,
      Real.cos_add_pi_div_two]; ring
  have s3 : Real.sin (t + 3 * Real.pi / 2) = -Real.cos t := by
    rw [show t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi by ring, Real.sin_add_pi,
      Real.sin_add_pi_div_two]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · simp only [point, quarterTurn, e1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ext <;> simp <;> ring
  · simp only [point, quarterTurn, e1, e2, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ext <;> simp <;> ring
  · simp only [point, quarterTurn, e2, e3, c3, s3, Real.cos_add_pi, Real.sin_add_pi]
    ext <;> simp <;> ring
  · simp only [sqDist, point, e1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have hr2 : r ^ 2 ≤ rho t ^ 2 := by
      have := hlow t
      nlinarith
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith [hsc]
