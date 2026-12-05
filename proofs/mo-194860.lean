import OMAStatements.S_mo_194860
import Mathlib

-- Counterexample: U = open unit ball of the sup metric (the square (-1,1)^2, volume 4), a = 1, b = 2.
-- The Lagrangian tests for a = 1 and b = 2 agree, but a map f with f '' U = U and
-- 2 * det (Df) = 1 on U would give volume U = (1/2) * volume U by the change of variables formula.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194860.main) := by
  intro h
  have hlag : ∀ T : Submodule ℝ OMA.S_mo_194860.Plane,
      OMA.S_mo_194860.lag 1 T ↔ OMA.S_mo_194860.lag 2 T := by
    intro T
    simp [OMA.S_mo_194860.lag, OMA.S_mo_194860.omega]
  obtain ⟨f, g, hbij, -, -, -, hf, -, hω⟩ :=
    h (Metric.ball 0 1) Metric.isOpen_ball 1 2 one_pos two_pos hlag
  have hdiff : DifferentiableOn ℝ f (Metric.ball 0 1) := hf.differentiableOn (by simp)
  have hdet : ∀ x ∈ Metric.ball (0 : OMA.S_mo_194860.Plane) 1,
      (fderiv ℝ f x).det = 1 / 2 := by
    intro x hx
    have h1 := hω x hx (Pi.single 0 1) (Pi.single 1 1)
    simp [OMA.S_mo_194860.omega] at h1
    have h2 : (fderiv ℝ f x).det = (LinearMap.toMatrix'
        (fderiv ℝ f x : OMA.S_mo_194860.Plane →ₗ[ℝ] OMA.S_mo_194860.Plane)).det := by
      rw [LinearMap.det_toMatrix']
    rw [h2, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    linarith
  have key := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
    (MeasureTheory.volume : MeasureTheory.Measure OMA.S_mo_194860.Plane)
    (s := Metric.ball (0 : OMA.S_mo_194860.Plane) 1) (f := f) (f' := fderiv ℝ f)
    measurableSet_ball
    (fun x hx => ((hdiff x hx).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt)
    hbij.injOn
  rw [hbij.image_eq] at key
  have hcongr : ∫⁻ x in Metric.ball (0 : OMA.S_mo_194860.Plane) 1,
      ENNReal.ofReal |(fderiv ℝ f x).det|
      = ∫⁻ _ in Metric.ball (0 : OMA.S_mo_194860.Plane) 1, ENNReal.ofReal (1 / 2) := by
    apply MeasureTheory.setLIntegral_congr_fun measurableSet_ball
    intro x hx
    simp only [hdet x hx]
    rw [abs_of_pos (by norm_num)]
  rw [hcongr, MeasureTheory.setLIntegral_const,
    Real.volume_pi_ball (0 : Fin 2 → ℝ) (by norm_num : (0 : ℝ) < 1),
    ← ENNReal.ofReal_mul (by norm_num)] at key
  rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at key
  norm_num at key
