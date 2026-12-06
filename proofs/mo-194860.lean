import OMAStatements.S_mo_194860
namespace OMA.X_mo_194860
open OMA.S_mo_194860 MeasureTheory

lemma det_eq (A : Plane →L[ℝ] Plane)
    (h : ∀ u v, omega 2 (A u) (A v) = omega 1 u v) : A.det = 1 / 2 := by
  have h1 := h (Pi.single 0 1) (Pi.single 1 1)
  simp only [omega] at h1
  have : A.det = (LinearMap.toMatrix' (A : Plane →ₗ[ℝ] Plane)).det := by
    rw [LinearMap.det_toMatrix']
  rw [this, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  simp at h1
  linarith

end OMA.X_mo_194860

open OMA.S_mo_194860 OMA.X_mo_194860 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194860.main) := by
  intro h
  obtain ⟨f, g, hbij, -, -, -, hf, -, hω⟩ := h (Metric.ball 0 1) Metric.isOpen_ball 1 2 one_pos two_pos
    (by intro T; simp [lag, omega])
  have hopen : IsOpen (Metric.ball (0 : Plane) 1) := Metric.isOpen_ball
  have hd : ∀ x ∈ Metric.ball (0 : Plane) 1,
      HasFDerivWithinAt f (fderiv ℝ f x) (Metric.ball (0 : Plane) 1) x := by
    intro x hx
    have := (hf.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hx)
    exact this.hasFDerivAt.hasFDerivWithinAt
  have key := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure Plane)
    hopen.measurableSet hd hbij.injOn
  rw [hbij.image_eq] at key
  have hdet : ∀ x ∈ Metric.ball (0 : Plane) 1, ENNReal.ofReal |(fderiv ℝ f x).det| = ENNReal.ofReal (1/2) := by
    intro x hx
    rw [det_eq _ (hω x hx)]
    norm_num
  rw [setLIntegral_congr_fun hopen.measurableSet hdet, setLIntegral_const] at key
  have hpos : 0 < volume (Metric.ball (0 : Plane) 1) := Metric.measure_ball_pos _ _ one_pos
  have hfin : volume (Metric.ball (0 : Plane) 1) < ⊤ := measure_ball_lt_top
  have hlt : ENNReal.ofReal (1/2) * volume (Metric.ball (0 : Plane) 1) < 1 * volume (Metric.ball (0 : Plane) 1) := by
    refine ENNReal.mul_lt_mul_left hpos.ne' hfin.ne ?_
    rw [ENNReal.ofReal_lt_one]; norm_num
  rw [key, one_mul] at hlt
  exact lt_irrefl _ hlt
