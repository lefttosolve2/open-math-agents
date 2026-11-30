import OMAStatements.S_mse_5102549
import Mathlib

open OMA.S_mse_5102549

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hc hper r hr hrle
  set f : ℝ → ℝ := fun t => rho (t + Real.pi / 2) - rho t with hf
  have hfc : Continuous f := by
    simp only [hf]; fun_prop
  have hneg : f (Real.pi / 2) = -f 0 := by
    simp only [hf, zero_add]
    rw [show Real.pi / 2 + Real.pi / 2 = 0 + Real.pi by ring, hper]
    ring
  have hex : ∃ t, f t = 0 := by
    rcases le_total (f 0) 0 with h | h
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by positivity) hfc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f 0) (f (Real.pi / 2)) from ⟨h, by rw [hneg]; linarith⟩)
      exact ⟨t, ht⟩
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by positivity) hfc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f (Real.pi / 2)) (f 0) from ⟨by rw [hneg]; linarith, h⟩)
      exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hex
  have h1 : rho (t + Real.pi / 2) = rho t := by simp only [hf] at ht; linarith
  have h2 : rho (t + Real.pi) = rho t := hper t
  have h3 : rho (t + 3 * Real.pi / 2) = rho t := by
    rw [show t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi by ring, hper, h1]
  have c1 : Real.cos (t + Real.pi / 2) = -Real.sin t := Real.cos_add_pi_div_two t
  have s1 : Real.sin (t + Real.pi / 2) = Real.cos t := Real.sin_add_pi_div_two t
  have c2 : Real.cos (t + Real.pi) = -Real.cos t := Real.cos_add_pi t
  have s2 : Real.sin (t + Real.pi) = -Real.sin t := Real.sin_add_pi t
  have c3 : Real.cos (t + 3 * Real.pi / 2) = Real.sin t := by
    rw [show t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi by ring, Real.cos_add_pi, c1]; ring
  have s3 : Real.sin (t + 3 * Real.pi / 2) = -Real.cos t := by
    rw [show t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi by ring, Real.sin_add_pi, s1]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · simp only [point, quarterTurn, h1, c1, s1, Prod.mk.injEq, and_true]; ring
  · simp only [point, quarterTurn, h1, h2, c1, s1, c2, s2, Prod.mk.injEq, and_true]; ring
  · simp only [point, quarterTurn, h3, h2, c2, s2, c3, s3, Prod.mk.injEq, and_true]; ring
  · simp only [sqDist, point, h1, c1, s1]
    have hR := hrle t
    have e : (rho t * Real.cos t - rho t * -Real.sin t) ^ 2 +
        (rho t * Real.sin t - rho t * Real.cos t) ^ 2 =
        2 * rho t ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [e, Real.sin_sq_add_cos_sq, mul_one]
    nlinarith
