import OMAStatements.S_mo_194860
open OMA.S_mo_194860
namespace OMAAux_S_mo_194860
open MeasureTheory
theorem main_aux : ¬ (∀ (U : Set Plane), IsOpen U → ∀ a b : ℝ, 0 < a → 0 < b →
    (∀ T, lag a T ↔ lag b T) → Symplectomorphic U a b) := by
  intro h
  let U : Set Plane := Metric.ball 0 1
  have hU : IsOpen U := Metric.isOpen_ball
  have hlag : ∀ T, lag 1 T ↔ lag 2 T := by
    intro T
    unfold lag omega
    refine and_congr_right (fun _ => forall₂_congr (fun u _ => forall₂_congr (fun v _ => ?_)))
    rw [mul_eq_zero, mul_eq_zero]
    norm_num
  obtain ⟨f, g, hbij, _, _, _, hf, _, hω⟩ := h U hU 1 2 one_pos two_pos hlag
  have hd : ∀ x ∈ U, HasFDerivWithinAt f (fderiv ℝ f x) U x := by
    intro x hx
    have : DifferentiableAt ℝ f x :=
      (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    exact this.hasFDerivAt.hasFDerivWithinAt
  have hdet : ∀ x ∈ U, |(fderiv ℝ f x).det| = 1/2 := by
    intro x hx
    have h1 := hω x hx (Pi.single 0 1) (Pi.single 1 1)
    unfold omega at h1
    simp at h1
    have h2 : (fderiv ℝ f x).det = 1/2 := by
      show LinearMap.det (fderiv ℝ f x : Plane →ₗ[ℝ] Plane) = 1/2
      rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
      simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
      linarith
    rw [h2, abs_of_pos]
    norm_num
  have key := lintegral_abs_det_fderiv_eq_addHaar_image volume hU.measurableSet hd hbij.injOn
  rw [hbij.image_eq, setLIntegral_congr_fun hU.measurableSet (g := fun _ => ENNReal.ofReal (1/2))
    (fun x hx => by rw [hdet x hx]), setLIntegral_const] at key
  have hfin : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : volume U ≠ 0 := (Metric.measure_ball_pos volume (0:Plane) one_pos).ne'
  have h1 := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
  have h2 : 0 < (volume U).toReal := ENNReal.toReal_pos hpos hfin
  linarith
end OMAAux_S_mo_194860

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194860.main) := by exact @OMAAux_S_mo_194860.main_aux
