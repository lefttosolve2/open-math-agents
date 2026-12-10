import OMAStatements.S_mo_474293

open OMA.S_mo_474293
open MeasureTheory
open scoped FourierTransform

namespace OMA.P_mo_474293

lemma lower (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.exp (r / 4)) ≤ cConst d r := by
  let V := EuclideanSpace ℝ (Fin d)
  let f : V → ℂ := fun y => (Real.exp (-‖y‖ ^ 2 + Real.sqrt r * ‖y‖) : ℝ)
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (1 / 2 : ℂ)) (by norm_num) (0 : ℂ) (0 : V)
  have hg' : Integrable (fun y : V => Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) := by
    convert hg.norm using 1
    funext y
    simp [Complex.norm_exp, Complex.div_re, Complex.div_im, ← Complex.ofReal_pow]
  have hf : Integrable f := by
    apply (hg'.const_mul (Real.exp (r / 2))).mono' hfc.aestronglyMeasurable
    filter_upwards with y
    dsimp [f]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (‖y‖ - Real.sqrt r), Real.sq_sqrt hr]
  have heven : (fun y : V => f (-y)) = f := by
    funext y
    simp [f]
  have hinv : 𝓕⁻ f = 𝓕 f := by rw [Real.fourierInv_eq_fourier_comp_neg, heven]
  have hc : cConst d r = ∫⁻ x : V, ‖𝓕 f x‖ₑ := by
    unfold cConst
    congr 1
    funext x
    rw [← hinv, Real.fourierInv_eq']
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul, real_inner_comm y x]
    dsimp [f]
    push_cast
    congr 1
    ring
  rw [hc]
  by_cases ht : (∫⁻ x : V, ‖𝓕 f x‖ₑ) = ⊤
  · rw [ht]
    exact le_top
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hFi : Integrable (𝓕 f) :=
    ⟨hcont.aestronglyMeasurable, lt_top_iff_ne_top.mpr ht⟩
  let x : V := EuclideanSpace.single ⟨0, hd⟩ (Real.sqrt r / 2)
  have hx : ‖x‖ = Real.sqrt r / 2 := by
    rw [show x = EuclideanSpace.single ⟨0, hd⟩ (Real.sqrt r / 2) from rfl,
      EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfx : ‖f x‖ = Real.exp (r / 4) := by
    dsimp [f]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hx]
    congr 1
    nlinarith [Real.sq_sqrt hr]
  have hi := hf.fourierInv_fourier_eq hFi hfc.continuousAt (v := x)
  rw [← ofReal_integral_norm_eq_lintegral_enorm hFi]
  apply ENNReal.ofReal_le_ofReal
  rw [← hfx, ← hi, Real.fourierInv_eq]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [Circle.norm_smul]
  exact le_rfl

end OMA.P_mo_474293

theorem OMA.solution : type_of% @OMA.S_mo_474293.main := by
  intro d hd
  refine ⟨OMA.P_mo_474293.lower d hd, ?_⟩
  rintro ⟨C, hC⟩
  let r : ℝ := 4 * ((C : ℝ) + 1)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have h := (OMA.P_mo_474293.lower d hd r hr).trans (hC r hr)
  rw [ENNReal.ofReal_le_coe] at h
  have he := Real.add_one_le_exp (r / 4)
  dsimp [r] at h he
  linarith
