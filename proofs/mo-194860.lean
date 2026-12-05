import OMAStatements.S_mo_194860
import Mathlib

/-!
Counterexample: the unit disc with a = 1, b = 2. Lagrangian lines do not depend on the positive
factor, but a symplectomorphism f would have Jacobian determinant 1/2 everywhere on the disc, so by
the change of variables formula the disc f '' U = U would have half its own (finite, positive) area.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194860.main) := by
  intro h
  have hT : ∀ T, OMA.S_mo_194860.lag 1 T ↔ OMA.S_mo_194860.lag 2 T := by
    intro T
    simp only [OMA.S_mo_194860.lag, OMA.S_mo_194860.omega, one_mul, mul_eq_zero, two_ne_zero,
      false_or]
  obtain ⟨f, g, hbij, -, -, -, hf, -, hω⟩ :=
    h (Metric.ball 0 1) Metric.isOpen_ball 1 2 one_pos two_pos hT
  have hd : ∀ x ∈ Metric.ball (0 : OMA.S_mo_194860.Plane) 1,
      HasFDerivWithinAt f (fderiv ℝ f x) (Metric.ball 0 1) x := fun x hx =>
    ((hf.differentiableOn (by simp) x hx).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt
  have hdet : ∀ x ∈ Metric.ball (0 : OMA.S_mo_194860.Plane) 1,
      ENNReal.ofReal |(fderiv ℝ f x).det| = ENNReal.ofReal (1 / 2) := by
    intro x hx
    have h1 := hω x hx (Pi.single 0 1) (Pi.single 1 1)
    unfold OMA.S_mo_194860.omega at h1
    have e : (1 : ℝ) * ((Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 *
        (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 -
        (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 *
        (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0) = 1 := by simp
    have h2 : (fderiv ℝ f x).det = 1 / 2 := by
      show LinearMap.det (fderiv ℝ f x : OMA.S_mo_194860.Plane →ₗ[ℝ] OMA.S_mo_194860.Plane) = 1 / 2
      rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
      simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
      linarith
    rw [h2, abs_of_pos (by norm_num)]
  have hcv := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image MeasureTheory.volume
    Metric.isOpen_ball.measurableSet hd hbij.injOn
  rw [MeasureTheory.setLIntegral_congr_fun Metric.isOpen_ball.measurableSet hdet,
    MeasureTheory.setLIntegral_const, hbij.image_eq] at hcv
  have hpos : 0 < MeasureTheory.volume (Metric.ball (0 : OMA.S_mo_194860.Plane) 1) :=
    Metric.measure_ball_pos _ _ one_pos
  have hfin : MeasureTheory.volume (Metric.ball (0 : OMA.S_mo_194860.Plane) 1) < ⊤ :=
    MeasureTheory.measure_ball_lt_top
  have h3 := congrArg ENNReal.toReal hcv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h3
  have h4 := ENNReal.toReal_pos hpos.ne' hfin.ne
  linarith
