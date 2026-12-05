import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1
import Mathlib

namespace Erdos114H3H2Proof

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal


section AffineInvariance

private lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 0) = c := by
    simp [Complex.coe_basisOneI]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 1) = c * Complex.I := by
    simp [Complex.coe_basisOneI]
  simp only [LinearMap.toMatrix_apply, h0, h1, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private noncomputable def f2 (t : ℝ) (a b z : ℂ) : ℝ :=
  ‖1 / (z - a)‖ + t * ‖1 / (z - b)‖ - ‖1 / (z - a) + (t : ℂ) * (1 / (z - b))‖

private lemma f2_nonneg {t : ℝ} (ht : 0 ≤ t) (a b z : ℂ) : 0 ≤ f2 t a b z := by
  unfold f2
  have htri := norm_add_le (1 / (z - a)) ((t : ℂ) * (1 / (z - b)))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht] at htri
  linarith

private lemma measurable_f2 (t : ℝ) (a b : ℂ) : Measurable (fun z : ℂ => f2 t a b z) := by
  unfold f2
  fun_prop

private noncomputable def E2 (t : ℝ) (a b : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (f2 t a b z)

private lemma E2_self {t : ℝ} (ht : 0 ≤ t) (a : ℂ) : E2 t a a = 0 := by
  unfold E2
  have hf : ∀ z : ℂ, f2 t a a z = 0 := by
    intro z
    unfold f2
    have h1 : (1 : ℂ) / (z - a) + (t : ℂ) * (1 / (z - a)) = ((1 + t : ℝ) : ℂ) * (1 / (z - a)) := by
      push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    ring
  simp [hf]

private lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ

private lemma E2_scale {t : ℝ} (ht : 0 ≤ t) (a b : ℂ) :
    E2 t a b = ENNReal.ofReal ‖b - a‖ * E2 t 0 1 := by
  by_cases hab : b = a
  · subst hab
    simp [E2_self ht]
  · set c : ℂ := b - a
    have hc : c ≠ 0 := sub_ne_zero.mpr hab
    have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let T : ℂ → ℂ := fun w => a + c * w
    have hT_img : T '' Set.univ = Set.univ := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      refine ⟨c⁻¹ * (z - a), ?_⟩
      dsimp [T]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, add_sub_cancel]
    have hT_inj : Set.InjOn T Set.univ := by
      intro x _ y _ hxy
      dsimp [T] at hxy
      exact mul_left_cancel₀ hc (add_left_cancel hxy)
    have hT_deriv : ∀ w ∈ (Set.univ : Set ℂ),
        HasFDerivWithinAt T ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) Set.univ w := by
      intro w _
      have hd : HasDerivAt T c w := by
        simpa [T, mul_one] using ((hasDerivAt_id w).const_mul c).const_add a
      exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure ℂ)) MeasurableSet.univ hT_deriv hT_inj
      (fun z => ENNReal.ofReal (f2 t a b z))
    rw [hT_img, Measure.restrict_univ] at hcov
    have hpt : ∀ w : ℂ,
        ENNReal.ofReal |((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det| *
          ENNReal.ofReal (f2 t a b (T w)) =
        ENNReal.ofReal ‖c‖ * ENNReal.ofReal (f2 t 0 1 w) := by
      intro w
      rw [det_complex_smul, abs_of_nonneg (sq_nonneg ‖c‖),
        ← ENNReal.ofReal_mul (sq_nonneg ‖c‖), ← ENNReal.ofReal_mul hc_norm.le]
      congr 1
      have h1 : T w - a = c * w := by dsimp [T]; ring
      have h2 : T w - b = c * (w - 1) := by dsimp [T, c]; ring
      have hdiv1 : (1 : ℂ) / (T w - a) = c⁻¹ * (1 / (w - 0)) := by
        rw [h1, sub_zero, one_div, mul_inv, one_div, mul_comm]
      have hdiv2 : (1 : ℂ) / (T w - b) = c⁻¹ * (1 / (w - 1)) := by
        rw [h2, one_div, mul_inv, one_div, mul_comm]
      unfold f2
      rw [hdiv1, hdiv2]
      have hcomb : c⁻¹ * (1 / (w - 0)) + (t : ℂ) * (c⁻¹ * (1 / (w - 1))) =
          c⁻¹ * (1 / (w - 0) + (t : ℂ) * (1 / (w - 1))) := by ring
      rw [hcomb, norm_mul, norm_mul, norm_mul, norm_inv]
      have hnorm0 : ‖c‖ ≠ 0 := hc_norm.ne'
      field_simp
    unfold E2
    rw [hcov]
    simp_rw [hpt]
    rw [MeasureTheory.lintegral_const_mul _ ((measurable_f2 t 0 1).ennreal_ofReal)]
    ring

end AffineInvariance

section EllipticPullback

private noncomputable def Phi (w : ℂ) : ℂ := (1 + Complex.cosh w) / 2

private def strip : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.im < 2 * Real.pi}

private lemma measurableSet_strip : MeasurableSet strip := by
  have h1 : MeasurableSet {w : ℂ | (0 : ℝ) < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re |>.measurableSet
  have h2 : MeasurableSet {w : ℂ | (0 : ℝ) < w.im} :=
    isOpen_lt continuous_const Complex.continuous_im |>.measurableSet
  have h3 : MeasurableSet {w : ℂ | w.im < 2 * Real.pi} :=
    isOpen_lt Complex.continuous_im continuous_const |>.measurableSet
  exact h1.inter (h2.inter h3)

private lemma injOn_Phi_strip : Set.InjOn Phi strip := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hcosh : Complex.cosh w₁ = Complex.cosh w₂ := by
    unfold Phi at heq
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z - 1) heq
    simpa [mul_div_cancel₀ _ h2] using this
  have hexp_eq : Complex.exp w₁ + Complex.exp (-w₁) = Complex.exp w₂ + Complex.exp (-w₂) := by
    unfold Complex.cosh at hcosh
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z) hcosh
    simpa [mul_div_cancel₀ _ h2] using this
  have hfac : (Complex.exp w₁ - Complex.exp w₂) *
      (1 - Complex.exp (-(w₁ + w₂))) = 0 := by
    have ha : Complex.exp (-(w₁ + w₂)) = Complex.exp (-w₁) * Complex.exp (-w₂) := by
      rw [neg_add, Complex.exp_add]
    rw [ha]
    have h1 : Complex.exp w₁ * Complex.exp (-w₁) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2 : Complex.exp w₂ * Complex.exp (-w₂) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination hexp_eq - Complex.exp (-w₂) * h1 + Complex.exp (-w₁) * h2
  have hne : 1 - Complex.exp (-(w₁ + w₂)) ≠ 0 := by
    intro h0
    have he1 : Complex.exp (-(w₁ + w₂)) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm he1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hneg : (-(w₁ + w₂)).re < 0 := by
      simp only [Complex.neg_re, Complex.add_re]
      linarith [hw₁.1, hw₂.1]
    have hlt : Real.exp (-(w₁ + w₂)).re < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith
  have he : Complex.exp w₁ = Complex.exp w₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have him : w₁.im = w₂.im + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re] using this
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn_lt : (n : ℝ) < 1 := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn_lt
    have h2 : -1 < n := by exact_mod_cast hn_gt
    omega
  simpa [hn0] using hn

private lemma cosh_re_im (u v : ℝ) :
    (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.cosh u * Real.cos v ∧
    (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)).im = Real.sinh u * Real.sin v := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma sinh_re_im (u v : ℝ) :
    (Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.sinh u * Real.cos v ∧
    (Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)).im = Real.cosh u * Real.sin v := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma elliptic_identities {u v : ℝ} (hu : 0 < u) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    ‖Phi w‖ = (Real.cosh u + Real.cos v) / 2 ∧
    ‖Phi w - 1‖ = (Real.cosh u - Real.cos v) / 2 ∧
    ‖Complex.sinh w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ ∧
    Phi w ≠ 0 ∧ Phi w - 1 ≠ 0 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  obtain ⟨hsre, hsim⟩ := sinh_re_im u v
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hcosh_gt : 1 < Real.cosh u := by
    have h1 := Real.one_le_cosh u
    have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    nlinarith [hcs, hsh]
  have hcos_bounds : -1 ≤ Real.cos v ∧ Real.cos v ≤ 1 := abs_le.mp (Real.abs_cos_le_one v)
  have hpos1 : 0 < (Real.cosh u + Real.cos v) / 2 := by linarith
  have hpos2 : 0 < (Real.cosh u - Real.cos v) / 2 := by linarith
  have hPre : (Phi w).re = (1 + Real.cosh u * Real.cos v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, hcre]
  have hPim : (Phi w).im = (Real.sinh u * Real.sin v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, zero_add, hcim]
  have hn1_sq : ‖Phi w‖ ^ 2 = ((Real.cosh u + Real.cos v) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hPre, hPim]
    linear_combination (-Real.sin v ^ 2 / 4) * hcs + ((Real.cosh u ^ 2 - 1) / 4) * hsc
  have hn2_sq : ‖Phi w - 1‖ ^ 2 = ((Real.cosh u - Real.cos v) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hPre, hPim]
    linear_combination (-Real.sin v ^ 2 / 4) * hcs + ((Real.cosh u ^ 2 - 1) / 4) * hsc
  have hn1 : ‖Phi w‖ = (Real.cosh u + Real.cos v) / 2 := by
    nlinarith [norm_nonneg (Phi w), hpos1, hn1_sq]
  have hn2 : ‖Phi w - 1‖ = (Real.cosh u - Real.cos v) / 2 := by
    nlinarith [norm_nonneg (Phi w - 1), hpos2, hn2_sq]
  have hdet : ‖Complex.sinh w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ := by
    rw [hn1, hn2, Complex.sq_norm, Complex.normSq_apply]
    dsimp only [w]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, hsre, hsim]
    linear_combination (-Real.cos v ^ 2 / 4) * hcs + (Real.cosh u ^ 2 / 4) * hsc
  have hne1 : Phi w ≠ 0 := norm_pos_iff.mp (by rw [hn1]; exact hpos1)
  have hne2 : Phi w - 1 ≠ 0 := norm_pos_iff.mp (by rw [hn2]; exact hpos2)
  exact ⟨hn1, hn2, hdet, hne1, hne2⟩

private lemma elliptic_sq_diff (t u v : ℝ) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    (((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2) ^ 2 -
      ‖(Phi w - 1) + (t : ℂ) * Phi w‖ ^ 2 = t * Real.sin v ^ 2 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hre : ((Phi w - 1) + (t : ℂ) * Phi w).re =
      ((1 + t) * Real.cosh u * Real.cos v + (t - 1)) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, hcre]
    ring
  have him : ((Phi w - 1) + (t : ℂ) * Phi w).im = ((1 + t) * Real.sinh u * Real.sin v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, hcim]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have haux : ((1 + t) * Real.cosh u * Real.cos v + (t - 1)) ^ 2 +
      ((1 + t) * Real.sinh u * Real.sin v) ^ 2 =
      ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) ^ 2 - 4 * t * Real.sin v ^ 2 := by
    linear_combination -((1 + t) ^ 2 * Real.sin v ^ 2) * hcs +
      ((1 + t) ^ 2 * Real.cosh u ^ 2 - (t - 1) ^ 2) * hsc
  linarith

private noncomputable def gEll (t u v : ℝ) : ℝ :=
  ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 -
    ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) + (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖

private lemma E2_ge_elliptic {t : ℝ} (_ht : 0 ≤ t) :
    (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) ≤ E2 t 0 1 := by
  have hderiv : ∀ w ∈ strip,
      HasFDerivWithinAt Phi
        (((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) strip w := by
    intro w _
    have hd : HasDerivAt Phi (Complex.sinh w / 2) w := by
      unfold Phi
      simpa using ((Complex.hasDerivAt_cosh w).const_add (1 : ℂ)).div_const (2 : ℂ)
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℂ)) measurableSet_strip hderiv injOn_Phi_strip
    (fun z => ENNReal.ofReal (f2 t 0 1 z))
  have hle : ∫⁻ w in strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := by
    rw [← hcov]
    exact MeasureTheory.setLIntegral_le_lintegral _ _
  have hval : ∀ w ∈ strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) =
      ENNReal.ofReal (gEll t w.re w.im) := by
    intro w hw
    have hw_eq : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
    obtain ⟨hn1, hn2, hdet, hne1, hne2⟩ := elliptic_identities (u := w.re) (v := w.im) hw.1
    rw [hw_eq] at hn1 hn2 hdet hne1 hne2
    rw [det_complex_smul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [hdet]
    unfold f2 gEll
    rw [hw_eq, sub_zero]
    have hcomb : (1 : ℂ) / Phi w + (t : ℂ) * (1 / (Phi w - 1)) =
        ((Phi w - 1) + (t : ℂ) * Phi w) / (Phi w * (Phi w - 1)) := by
      field_simp [hne1, hne2]
    rw [hcomb]
    simp only [norm_div, norm_mul, norm_one]
    have hn1_pos : ‖Phi w‖ ≠ 0 := norm_ne_zero_iff.mpr hne1
    have hn2_pos : ‖Phi w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr hne2
    have hring : ‖Phi w‖ * ‖Phi w - 1‖ *
        (1 / ‖Phi w‖ + t * (1 / ‖Phi w - 1‖) -
          ‖Phi w - 1 + (t : ℂ) * Phi w‖ / (‖Phi w‖ * ‖Phi w - 1‖)) =
        ‖Phi w - 1‖ + t * ‖Phi w‖ - ‖Phi w - 1 + (t : ℂ) * Phi w‖ := by
      field_simp [hn1_pos, hn2_pos]
    rw [hring, hn1, hn2]
    ring
  have hstrip_eq : ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) := by
    have mp := Complex.volume_preserving_equiv_real_prod
    have hmeq : ∀ w : ℂ, Complex.measurableEquivRealProd w = (w.re, w.im) := fun _ => rfl
    have hpre : Complex.measurableEquivRealProd ⁻¹'
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = strip := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, hmeq]
      rfl
    have h1 : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t p.1 p.2) =
        ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := by
      rw [← hpre]
      exact (mp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).symm
    rw [← h1]
    have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2)) := by
      unfold gEll Phi
      fun_prop
    exact MeasureTheory.setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
      hmeas.aemeasurable
  unfold E2
  gcongr
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (gEll t u v)
      = ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := hstrip_eq.symm
    _ = ∫⁻ w in strip,
          ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_strip (fun w hw => (hval w hw).symm)
    _ ≤ ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := hle

end EllipticPullback

section PoissonHelper

private lemma poisson_integral {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2) = Real.pi := by
  have hden1 : ∀ v : ℝ, 0 < 1 + r * Real.cos v := by
    intro v
    have h1 : |r * Real.cos v| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one v)
    have h2 : -|r| ≤ r * Real.cos v := (abs_le.mp h1).1
    linarith
  have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
    intro v
    have h1 : 1 + 2 * r * Real.cos v + r ^ 2 = (1 + r * Real.cos v) ^ 2 + (r * Real.sin v) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq v]
    rw [h1]
    have hp := hden1 v
    positivity
  let F : ℝ → ℝ := fun v => v - 2 * Real.arctan (r * Real.sin v / (1 + r * Real.cos v))
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2)) v := by
    intro v _
    have hd1 : 1 + r * Real.cos v ≠ 0 := (hden1 v).ne'
    have hd2 : 1 + 2 * r * Real.cos v + r ^ 2 ≠ 0 := (hden2 v).ne'
    have hnum : HasDerivAt (fun x => r * Real.sin x) (r * Real.cos v) v :=
      (Real.hasDerivAt_sin v).const_mul r
    have hden : HasDerivAt (fun x => 1 + r * Real.cos x) (-(r * Real.sin v)) v := by
      simpa [mul_neg] using ((Real.hasDerivAt_cos v).const_mul r).const_add 1
    have hq := hnum.div hden hd1
    have hq_val : (r * Real.cos v * (1 + r * Real.cos v) - r * Real.sin v * -(r * Real.sin v)) /
        (1 + r * Real.cos v) ^ 2 = (r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2 := by
      congr 1
      nlinarith [Real.sin_sq_add_cos_sq v]
    rw [hq_val] at hq
    have hatan := (Real.hasDerivAt_arctan (r * Real.sin v / (1 + r * Real.cos v))).comp v hq
    have hF := (hasDerivAt_id v).sub (hatan.const_mul 2)
    have hsimp : 1 - 2 * (1 / (1 + (r * Real.sin v / (1 + r * Real.cos v)) ^ 2) *
        ((r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2)) =
        (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2) := by
      have hsq : 1 + (r * Real.sin v / (1 + r * Real.cos v)) ^ 2 =
          (1 + 2 * r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2 := by
        field_simp [hd1]
        nlinarith [Real.sin_sq_add_cos_sq v]
      rw [hsq]
      field_simp [hd1, hd2]
      ring
    exact hF.congr_deriv hsimp
  have hint : IntervalIntegrable (fun v => (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) (fun v => (hden2 v).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

private lemma sin_sq_div_poisson {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2) = Real.pi / 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_one]
    have h := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) 0
    simp only [Nat.cast_zero, zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, Real.sin_zero, Real.sin_pi, pow_one, zero_mul, sub_self, zero_div] at h
    linarith
  · have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
      intro v
      have h1 : |r * Real.cos v| ≤ |r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one v)
      have h2 : -|r| ≤ r * Real.cos v := (abs_le.mp h1).1
      have hpos : 0 < 1 + r * Real.cos v := by linarith
      have hsq : 1 + 2 * r * Real.cos v + r ^ 2 = (1 + r * Real.cos v) ^ 2 + (r * Real.sin v) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq v]
      rw [hsq]; positivity
    have hrew : ∀ v : ℝ,
        Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2) =
        (1 / (4 * r ^ 2)) *
          ((1 + r ^ 2 - 2 * r * Real.cos v) -
            (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))) := by
      intro v
      have hd := (hden2 v).ne'
      have h4r : 4 * r ^ 2 ≠ 0 := by positivity
      field_simp [hd, h4r]
      nlinarith [Real.sin_sq_add_cos_sq v]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun v => 1 + r ^ 2 - 2 * r * Real.cos v) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun v => (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))) volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_const.div (by fun_prop) (fun v => (hden2 v).ne'))
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, poisson_integral hr]
    have hcos : ∫ v in (0 : ℝ)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos v) =
        (1 + r ^ 2) * Real.pi := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_cos]
      simp [sub_zero, mul_comm]
    rw [hcos]
    field_simp [hr0]
    ring

private lemma integral_sin_sq_div_add_cos {A B : ℝ} (hAB : |B| < A) :
    ∫ v in (0 : ℝ)..(2 * Real.pi), Real.sin v ^ 2 / (A + B * Real.cos v) =
      2 * Real.pi / (A + Real.sqrt (A ^ 2 - B ^ 2)) := by
  have hA0 : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hA2B2 : 0 < A ^ 2 - B ^ 2 := by
    have : B ^ 2 < A ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hA0])
    linarith
  have hden : ∀ v : ℝ, 0 < A + B * Real.cos v := by
    intro v
    have h1 : |B * Real.cos v| ≤ |B| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg B) (Real.abs_cos_le_one v)
    have h2 : -|B| ≤ B * Real.cos v := (abs_le.mp h1).1
    linarith
  have hcont : Continuous (fun v => Real.sin v ^ 2 / (A + B * Real.cos v)) :=
    (by fun_prop : Continuous _).div (by fun_prop) (fun v => (hden v).ne')
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hsym : ∫ v in Real.pi..(2 * Real.pi), Real.sin v ^ 2 / (A + B * Real.cos v) =
      ∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / (A + B * Real.cos v) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v => Real.sin v ^ 2 / (A + B * Real.cos v)) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro v _
    have h1 : Real.sin (2 * Real.pi - v) = -Real.sin v := by
      rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
    have h2 : Real.cos (2 * Real.pi - v) = Real.cos v := by
      rw [Real.cos_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
    dsimp only
    rw [h1, h2, neg_sq]
  rw [← hsplit, hsym, ← two_mul]
  let D : ℝ := A + Real.sqrt (A ^ 2 - B ^ 2)
  have hD0 : 0 < D := by dsimp [D]; positivity
  let r : ℝ := B / D
  have hr_abs : |r| < 1 := by
    dsimp [r, D]
    rw [abs_div, abs_of_pos hD0, div_lt_one hD0]
    linarith [Real.sqrt_pos.mpr hA2B2]
  have hrel : ∀ v : ℝ,
      A + B * Real.cos v = (D / 2) * (1 + 2 * r * Real.cos v + r ^ 2) := by
    intro v
    have hsq : Real.sqrt (A ^ 2 - B ^ 2) ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hA2B2.le
    dsimp [r]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
    dsimp [D]
    nlinarith [hsq]
  have hrew : ∀ v : ℝ, Real.sin v ^ 2 / (A + B * Real.cos v) =
      (2 / D) * (Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2)) := by
    intro v
    rw [hrel v]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, sin_sq_div_poisson hr_abs]
  dsimp [D]
  field_simp [hD0.ne']


end PoissonHelper

section PartTwoLowerBound

private def cQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => cQ k * (2 * k + 1) / (2 * k + 4)

private def wQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => wQ k * (2 * k + 3) / (2 * k + 4)

private def vQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => vQ k * (2 * k + 1) / (2 * k + 2)

private lemma cQ_nonneg (k : ℕ) : 0 ≤ cQ k := by
  induction k with
  | zero => norm_num [cQ]
  | succ k ih =>
    unfold cQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma wQ_nonneg (k : ℕ) : 0 ≤ wQ k := by
  induction k with
  | zero => norm_num [wQ]
  | succ k ih =>
    unfold wQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma vQ_nonneg (k : ℕ) : 0 ≤ vQ k := by
  induction k with
  | zero => norm_num [vQ]
  | succ k ih =>
    unfold vQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma cQ_eq_catalan (k : ℕ) : cQ k = (catalan k : ℚ) / (2 * 4 ^ k) := by
  induction k with
  | zero => simp [cQ]
  | succ k ih =>
    rw [cQ, ih]
    have hcb : ((k + 1 : ℕ) : ℚ) * ((k + 1).centralBinom : ℚ) =
        2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hc1 : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = (k.centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom k
    have hc2 : ((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) = ((k + 1).centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom (k + 1)
    have hrec : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = (4 * (k : ℚ) + 2) * (catalan k : ℚ) := by
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk1
      push_cast at hcb hc1 hc2
      linear_combination (k + 1 : ℚ) * hc2 + hcb - 2 * (2 * k + 1) * hc1
    have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
    have hd2 : (4 : ℚ) ^ k ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hd1, hd2]
    linear_combination -2 * hrec

private lemma cQ_conv (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), cQ i * cQ (n - i) = 2 * cQ (n + 1) := by
  have h1 : ∀ i ∈ Finset.range (n + 1),
      cQ i * cQ (n - i) = ((catalan i * catalan (n - i) : ℕ) : ℚ) / (4 * 4 ^ n) := by
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [cQ_eq_catalan, cQ_eq_catalan, Nat.cast_mul, div_mul_div_comm]
    congr 1
    calc (2 * (4 : ℚ) ^ i) * (2 * 4 ^ (n - i))
        = 4 * (4 ^ i * 4 ^ (n - i)) := by ring
      _ = 4 * 4 ^ (i + (n - i)) := by rw [← pow_add]
      _ = 4 * 4 ^ n := by rw [Nat.add_sub_of_le hle]
  have hcat : (∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i)) = catalan (n + 1) := by
    rw [catalan_succ, Finset.sum_range]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Nat.cast_sum, hcat,
    cQ_eq_catalan, pow_succ]
  have hd : (4 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hd]

private lemma catalan_poly_le_one_sub_sqrt (N : ℕ) (hN : 1 ≤ N) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ k ∈ Finset.range N, (cQ k : ℝ) * x ^ (k + 1) ≤ 1 - Real.sqrt (1 - x) := by
  let P : ℝ → ℝ := fun y => ∑ k ∈ Finset.range N, (cQ k : ℝ) * y ^ (k + 1)
  have hsq_ge : ∀ y : ℝ, 0 ≤ y → 1 - y ≤ (1 - P y) ^ 2 := by
    intro y hy
    have hsq : (P y) ^ 2 =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      rw [pow_add, pow_add]
      ring
    let lo := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 + 1 < N)
    let hi := (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 + 1 < N))
    have hsplit : (P y) ^ 2 =
        (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) +
        (∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) := by
      rw [hsq, Finset.sum_filter_add_sum_filter_not]
    have hhi_nn : 0 ≤ ∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      apply Finset.sum_nonneg
      intro p _
      have h1 : (0 : ℝ) ≤ (cQ p.1 : ℝ) := by exact_mod_cast cQ_nonneg p.1
      have h2 : (0 : ℝ) ≤ (cQ p.2 : ℝ) := by exact_mod_cast cQ_nonneg p.2
      positivity
    have hlo_eq : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
        2 * P y - y := by
      have hfiber : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          ∑ n ∈ Finset.range (N - 1),
            ∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
              ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
        intro p hp
        simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      rw [hfiber]
      have hterm : ∀ n ∈ Finset.range (N - 1),
          (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          2 * (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        intro n hn
        have hnlt : n < N - 1 := Finset.mem_range.mp hn
        have hbij : (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
            ∑ i ∈ Finset.range (n + 1), ((cQ i * cQ (n - i) : ℚ) : ℝ) * y ^ (n + 2) := by
          symm
          refine Finset.sum_bij (fun i _ => (i, n - i)) ?_ ?_ ?_ ?_
          · intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · intro i₁ _ i₂ _ h
            exact congrArg Prod.fst h
          · intro p hp
            simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
            ext
            · rfl
            · dsimp only; omega
          · intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Nat.add_sub_of_le hi', Rat.cast_mul]
        rw [hbij, ← Finset.sum_mul, ← Rat.cast_sum, cQ_conv n]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      have hP_split : P y = (cQ 0 : ℝ) * y ^ 1 +
          ∑ n ∈ Finset.range (N - 1), (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        dsimp [P]
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [Finset.sum_range_succ']
        rw [add_comm]
      have hc0 : (cQ 0 : ℝ) = 1 / 2 := by norm_num [cQ]
      rw [hP_split, hc0, mul_add, Finset.mul_sum]
      simp_rw [← mul_assoc]
      ring
    nlinarith [hsplit, hhi_nn, hlo_eq]
  have hP_le1 : ∀ y : ℝ, 0 ≤ y → y < 1 → P y ≤ 1 := by
    intro y hy0 hy1
    by_contra! hgt
    have hcont : ContinuousOn (fun s => 1 - P s) (Set.Icc 0 y) := by
      dsimp [P]
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (1 - P y) (1 - P 0) := by
      have hP0 : P 0 = 0 := by
        dsimp [P]
        apply Finset.sum_eq_zero
        intro k _
        simp [zero_pow (Nat.succ_ne_zero k)]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy0 hcont hmem
    dsimp only at hz0
    have hbad := hsq_ge z hz.1
    rw [hz0] at hbad
    linarith [hz.2]
  have hPx_le1 : P x ≤ 1 := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · have hcont : Continuous P := by dsimp [P]; fun_prop
      have htend : Filter.Tendsto (fun n : ℕ => P (1 - 1 / ((n : ℝ) + 2)))
          Filter.atTop (𝓝 (P 1)) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
            Filter.atTop (𝓝 1) := by
          have ha : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub ha
        exact hcont.continuousAt.tendsto.comp h1
      exact le_of_tendsto htend (Filter.Eventually.of_forall fun n => by
        apply hP_le1
        · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one this]; linarith
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith)
    · exact hP_le1 x hx0 hlt
  have hrt : Real.sqrt (1 - x) ≤ 1 - P x := by
    rw [Real.sqrt_le_left (by linarith)]
    exact hsq_ge x hx0
  linarith

private lemma integral_sin_even (k : ℕ) :
    ∫ v in (0 : ℝ)..(2 * Real.pi), Real.sin v ^ (2 * (k + 1)) = 2 * Real.pi * (wQ k : ℝ) := by
  induction k with
  | zero =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) 0
    simp only [Nat.cast_zero, zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, Real.sin_zero, Real.sin_two_pi, pow_one, zero_mul, sub_self, zero_div] at h
    norm_num [wQ]
    linarith
  | succ k ih =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * (k + 1))
    rw [show 2 * (k + 1) + 2 = 2 * (k + 1 + 1) by omega] at h
    rw [h, ih]
    simp only [Real.sin_zero, Real.sin_two_pi, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_self,
      zero_div, zero_add, wQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_natCast]
    push_cast
    ring

private lemma integral_cos_even (k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k) = (Real.pi / 2) * (vQ k : ℝ) := by
  induction k with
  | zero =>
    simp [vQ]
  | succ k ih =>
    have h := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi / 2) (2 * k)
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    rw [h, ih]
    simp only [Real.cos_pi_div_two, Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul,
      mul_zero, sub_self, zero_div, zero_add, vQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast]
    push_cast
    ring

private lemma lintegral_inv_cosh_odd_ge (k : ℕ) :
    ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
  let f : ℝ → ℝ := fun θ => Real.arsinh (Real.tan θ)
  have hsub : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioi (0 : ℝ) := by
    rintro u ⟨θ, hθ, rfl⟩
    dsimp [f]
    have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    have hsh : Real.sinh 0 < Real.sinh (Real.arsinh (Real.tan θ)) := by
      rw [Real.sinh_zero, Real.sinh_arsinh]; exact htan
    exact Real.sinh_strictMono.lt_iff_lt.mp hsh
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro a ha b hb hab
    have htan : Real.tan a = Real.tan b := by
      have := congrArg Real.sinh hab
      simpa [f, Real.sinh_arsinh] using this
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [Real.pi_pos, ha.1], ha.2⟩
      ⟨by linarith [Real.pi_pos, hb.1], hb.2⟩ htan
  have hcos_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hrt_cos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sqrt (1 + Real.tan θ ^ 2) = (Real.cos θ)⁻¹ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [Real.tan_eq_sin_div_cos]
    have h1 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = ((Real.cos θ)⁻¹) ^ 2 := by
      field_simp [hc.ne']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq (by positivity)]
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (Real.cos θ)⁻¹ (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    have h1 : HasDerivAt Real.tan (Real.cos θ ^ 2)⁻¹ θ := by
      simpa [one_div] using Real.hasDerivAt_tan hc.ne'
    have h2 : HasDerivAt Real.arsinh (Real.sqrt (1 + Real.tan θ ^ 2))⁻¹ (Real.tan θ) :=
      Real.hasDerivAt_arsinh (Real.tan θ)
    have h3 := h2.comp θ h1
    rw [hrt_cos θ hθ, inv_inv] at h3
    have hsimp : Real.cos θ * (Real.cos θ ^ 2)⁻¹ = (Real.cos θ)⁻¹ := by
      field_simp [hc.ne']
    rw [hsimp] at h3
    exact h3.hasDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo hderiv hinj
    (fun u => ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹))
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal |(Real.cos θ)⁻¹| * ENNReal.ofReal (((Real.cosh (f θ)) ^ (2 * k + 1))⁻¹) =
        ENNReal.ofReal (Real.cos θ ^ (2 * k)) := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [abs_of_pos (inv_pos.mpr hc), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [f]
    rw [Real.cosh_arsinh, hrt_cos θ hθ, inv_pow, inv_inv, pow_succ]
    field_simp [hc.ne']
  have hint_oo : IntegrableOn (fun θ => Real.cos θ ^ (2 * k)) (Set.Ioo 0 (Real.pi / 2)) volume :=
    ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn_oo : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))]
      fun θ => Real.cos θ ^ (2 * k) :=
    Filter.Eventually.of_forall (fun θ => by
      dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
  calc ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ))
      = ENNReal.ofReal (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k)) := by
        rw [integral_cos_even k]
    _ = ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.cos θ ^ (2 * k)) := by
        rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.cos θ ^ (2 * k)) :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_oo hnn_oo
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal |(Real.cos θ)⁻¹| * ENNReal.ofReal (((Real.cosh (f θ)) ^ (2 * k + 1))⁻¹) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => (hpt θ hθ).symm)
    _ = ∫⁻ u in f '' Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := hcov.symm
    _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) :=
        MeasureTheory.lintegral_mono_set hsub

def aNat : ℕ → ℕ
  | 0 => 250000000
  | k + 1 => (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))

def sumNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, a, acc =>
    let k := 38 - (n + 1)
    sumNat n ((a * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))) (acc + a)

private lemma aNat_le_term (k : ℕ) :
    (aNat k : ℚ) / 1000000000 ≤ cQ k * wQ k * vQ k := by
  induction k with
  | zero => norm_num [aNat, cQ, wQ, vQ]
  | succ k ih =>
    have hdiv : ((aNat (k + 1) : ℕ) : ℚ) *
        (((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) : ℚ) ≤
        ((aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1))
        ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))
    have hden_pos : (0 : ℚ) < ((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) := by positivity
    have hstep : (aNat (k + 1) : ℚ) / 1000000000 ≤
        ((aNat k : ℚ) / 1000000000) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      push_cast at hdiv hden_pos
      have h1 : (aNat (k + 1) : ℚ) ≤
          ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) :=
        (le_div_iff₀ hden_pos).mpr hdiv
      have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℚ) ≤ 1000000000)
      linarith [show ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) / 1000000000 =
          ((aNat k : ℚ) / 1000000000) *
            (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
              ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) by ring]
    have hfac_nn : (0 : ℚ) ≤
        ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
          ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right ih hfac_nn
    have hrhs : cQ (k + 1) * wQ (k + 1) * vQ (k + 1) =
        (cQ k * wQ k * vQ k) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      rw [cQ, wQ, vQ]
      have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
      have hd2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
      field_simp [hd1, hd2]
    linarith

private lemma sumNat_eq (n : ℕ) (hn : n ≤ 38) (acc : ℕ) :
    sumNat n (aNat (38 - n)) acc = acc + ∑ j ∈ Finset.range n, aNat (38 - n + j) := by
  induction n generalizing acc with
  | zero => simp [sumNat]
  | succ n ih =>
    have hn' : n ≤ 38 := by omega
    have hk : 38 - (n + 1) + 1 = 38 - n := by omega
    unfold sumNat
    dsimp only
    have ha : (aNat (38 - (n + 1)) * (2 * (38 - (n + 1)) + 1) * (2 * (38 - (n + 1)) + 3) *
        (2 * (38 - (n + 1)) + 1)) /
        ((2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 2)) =
        aNat (38 - n) := by
      rw [← hk, aNat]
    rw [ha, ih hn', Finset.sum_range_succ']
    have hidx : ∀ j : ℕ, 38 - n + j = 38 - (n + 1) + (j + 1) := fun j => by omega
    simp_rw [hidx, Nat.add_zero]
    omega

private lemma nat_sum38_ge : 91300000000000 ≤ 314159 * sumNat 38 250000000 0 := by decide

private lemma rational_sum38_ge :
    (913 / 1000 : ℚ) ≤ (314159 / 100000 : ℚ) * ∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k := by
  have heq : ∑ k ∈ Finset.range 38, aNat k = sumNat 38 250000000 0 := by
    have h := sumNat_eq 38 le_rfl 0
    simpa [aNat] using h.symm
  have hle : ((∑ k ∈ Finset.range 38, aNat k : ℕ) : ℚ) / 1000000000 ≤
      ∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun k _ => aNat_le_term k)
  have hnat : (91300000000000 : ℚ) ≤ 314159 * ((∑ k ∈ Finset.range 38, aNat k : ℕ) : ℚ) := by
    rw [heq]
    exact_mod_cast nat_sum38_ge
  linarith

private lemma E2_one_ge_913 : ENNReal.ofReal (913 / 1000 : ℝ) ≤ E2 1 0 1 := by
  have hg1 : ∀ u v : ℝ, 0 < u →
      ∑ k ∈ Finset.range 38,
        (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹ ≤
        gEll 1 u v := by
    intro u v hu
    have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
    have hcosh_ge1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have hR_sq : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
        Real.cosh u ^ 2 - Real.sin v ^ 2 := by
      have hd := elliptic_sq_diff 1 u v
      norm_num at hd
      linarith
    have hR : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ =
        Real.sqrt (Real.cosh u ^ 2 - Real.sin v ^ 2) := by
      rw [← hR_sq, Real.sqrt_sq (norm_nonneg _)]
    have hg_eq : gEll 1 u v = Real.cosh u * (1 - Real.sqrt (1 - Real.sin v ^ 2 / Real.cosh u ^ 2)) := by
      unfold gEll
      norm_num
      rw [hR]
      have hfactor : Real.cosh u ^ 2 - Real.sin v ^ 2 =
          Real.cosh u ^ 2 * (1 - Real.sin v ^ 2 / Real.cosh u ^ 2) := by
        field_simp [hcosh_pos.ne']
      rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcosh_pos.le]
      ring
    rw [hg_eq]
    have hx0 : 0 ≤ Real.sin v ^ 2 / Real.cosh u ^ 2 := by positivity
    have hx1 : Real.sin v ^ 2 / Real.cosh u ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs : Real.sin v ^ 2 ≤ 1 := Real.sin_sq_le_one v
      nlinarith [hcosh_ge1, hs]
    have hpoly := catalan_poly_le_one_sub_sqrt 38 (by omega)
      (Real.sin v ^ 2 / Real.cosh u ^ 2) hx0 hx1
    have hmul := mul_le_mul_of_nonneg_left hpoly hcosh_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans ?_ hmul
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro k _
    rw [div_pow, ← pow_mul, ← pow_mul]
    have hpow : Real.cosh u * (Real.cosh u ^ (2 * (k + 1)))⁻¹ =
        (Real.cosh u ^ (2 * k + 1))⁻¹ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_inv]
      field_simp [hcosh_pos.ne']
    have hring : (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * (Real.cosh u ^ (2 * k + 1))⁻¹ =
        Real.cosh u * ((cQ k : ℝ) * (Real.sin v ^ (2 * (k + 1)) / Real.cosh u ^ (2 * (k + 1)))) := by
      rw [div_eq_mul_inv]
      linear_combination (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * hpow.symm
    exact hring
  have hterm_int : ∀ k : ℕ,
      ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
    intro k
    have hc_nn : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
    have hpt : ∀ u v : ℝ,
        ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) =
        ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) *
          ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) := by
      intro u v
      have hs_nn : 0 ≤ Real.sin v ^ (2 * (k + 1)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hc_pos : 0 ≤ ((Real.cosh u) ^ (2 * k + 1))⁻¹ := by positivity
      rw [← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_mul (mul_nonneg hc_nn hc_pos)]
      congr 1; ring
    simp_rw [hpt]
    have hsin_eq : ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) =
        ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ)) := by
      have hint : IntegrableOn (fun v => Real.sin v ^ (2 * (k + 1)))
          (Set.Ioo 0 (2 * Real.pi)) volume :=
        ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
          fun v => Real.sin v ^ (2 * (k + 1)) :=
        Filter.Eventually.of_forall fun v => by dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity), integral_sin_even k]
    have hpull : ∀ u : ℝ,
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) *
            ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) =
        (ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ))) *
          ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
      intro u
      rw [MeasureTheory.lintegral_const_mul _ (by fun_prop), hsin_eq]
      ring
    simp_rw [hpull]
    rw [MeasureTheory.lintegral_const_mul _ (by fun_prop)]
    have hw_nn : (0 : ℝ) ≤ (wQ k : ℝ) := by exact_mod_cast wQ_nonneg k
    have hv_nn : (0 : ℝ) ≤ (vQ k : ℝ) := by exact_mod_cast vQ_nonneg k
    have hprod_eq : ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) =
        (ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ))) *
          ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ)) := by
      rw [← ENNReal.ofReal_mul hc_nn,
        ← ENNReal.ofReal_mul (mul_nonneg hc_nn (by positivity))]
      congr 1
      push_cast
      ring
    rw [hprod_eq]
    gcongr
    exact lintegral_inv_cosh_odd_ge k
  have hsum_le : ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll 1 u v) := by
    have hcast : ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) =
        ∑ k ∈ Finset.range 38, ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) := by
      rw [Rat.cast_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      intro k _
      have hqnn : 0 ≤ cQ k * wQ k * vQ k :=
        mul_nonneg (mul_nonneg (cQ_nonneg k) (wQ_nonneg k)) (vQ_nonneg k)
      have hR : (0 : ℝ) ≤ (cQ k * wQ k * vQ k : ℚ) := by exact_mod_cast hqnn
      positivity
    rw [hcast]
    calc ∑ k ∈ Finset.range 38, ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ))
        ≤ ∑ k ∈ Finset.range 38,
            ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) :=
          Finset.sum_le_sum (fun k _ => hterm_int k)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range 38,
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _
          have hm : Measurable (fun p : ℝ × ℝ =>
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin p.2 ^ (2 * (k + 1)) *
                ((Real.cosh p.1) ^ (2 * k + 1))⁻¹)) := by fun_prop
          exact hm.lintegral_prod_right'
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∑ k ∈ Finset.range 38,
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _; fun_prop
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (∑ k ∈ Finset.range 38,
              (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun v _ => ?_)
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro k _
          have h1 : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
          have h2 : 0 ≤ Real.sin v ^ (2 * (k + 1)) := by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
          have h3 : 0 ≤ ((Real.cosh u) ^ (2 * k + 1))⁻¹ := by positivity
          positivity
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v) := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_)
          exact MeasureTheory.setLIntegral_mono' measurableSet_Ioo
            (fun v _ => ENNReal.ofReal_le_ofReal (hg1 u v hu))
  have hpi_bound : (913 / 1000 : ℝ) ≤ Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) := by
    have hq : (913 / 1000 : ℝ) ≤ (314159 / 100000 : ℝ) *
        ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr rational_sum38_ge
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using h
    have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have hsum_nn : (0 : ℝ) ≤ ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have : 0 ≤ (314159 / 100000 : ℝ) * ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
        linarith
      nlinarith
    exact hq.trans (mul_le_mul_of_nonneg_right hpi hsum_nn)
  have hdiv_pi : ENNReal.ofReal (Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) =
      (ENNReal.ofReal Real.pi)⁻¹ *
        ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) := by
    rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne']
  calc ENNReal.ofReal (913 / 1000 : ℝ)
      ≤ ENNReal.ofReal (Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) :=
        ENNReal.ofReal_le_ofReal hpi_bound
    _ = (ENNReal.ofReal Real.pi)⁻¹ *
          ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) :=
        hdiv_pi
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v) := by gcongr
    _ ≤ E2 1 0 1 := E2_ge_elliptic (by norm_num)

end PartTwoLowerBound

section ExactEllipticAndSymmetry

private lemma volume_complex_im_zero :
    (volume : Measure ℂ) {z : ℂ | z.im = 0} = 0 := by
  have mp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹'
      ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = {z : ℂ | z.im = 0} := by
    ext z
    simp [Complex.measurableEquivRealProd]
  have hm : NullMeasurableSet ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ))
      (volume : Measure (ℝ × ℝ)) :=
    (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet
  rw [← hpre, mp.measure_preimage hm, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_singleton, mul_zero]

private lemma phi_strip_covers_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ∈ Phi '' strip := by
  let b : ℂ := 2 * z - 1
  have hb_im : b.im ≠ 0 := by
    dsimp [b]
    simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_im, zero_mul, add_zero, sub_zero]
    exact mul_ne_zero (by norm_num) hz
  let P : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (b ^ 2 - 1)
  have hdeg : P.degree ≠ 0 := by
    dsimp [P]
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
    decide
  obtain ⟨Δ, hΔ⟩ := IsAlgClosed.exists_root P hdeg
  have hΔ2 : Δ ^ 2 = b ^ 2 - 1 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hΔ
    exact sub_eq_zero.mp hΔ
  let ζ₁ : ℂ := b + Δ
  let ζ₂ : ℂ := b - Δ
  have hmul : ζ₁ * ζ₂ = 1 := by
    dsimp [ζ₁, ζ₂]
    linear_combination -hΔ2
  have hsum : ζ₁ + ζ₂ = 2 * b := by dsimp [ζ₁, ζ₂]; ring
  have hnorm_prod : ‖ζ₁‖ * ‖ζ₂‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  have hne_unit : ‖ζ₁‖ ≠ 1 := by
    intro hn1
    have hconj1 : ζ₁ * (starRingEnd ℂ) ζ₁ = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hn1, one_pow, Complex.ofReal_one]
    have hinv : ζ₂ = (starRingEnd ℂ) ζ₁ := by
      apply mul_left_cancel₀ (show ζ₁ ≠ 0 from fun h => by simp [h] at hn1)
      rw [hmul, hconj1]
    have him0 : (ζ₁ + ζ₂).im = 0 := by
      rw [hinv, Complex.add_im, Complex.conj_im, add_neg_cancel]
    rw [hsum] at him0
    have h2b : (2 * b).im = 2 * b.im := by
      simp [Complex.mul_im]
    exact hb_im (by linarith)
  have hexists : ∃ ζ : ℂ, 1 < ‖ζ‖ ∧ ζ + ζ⁻¹ = 2 * b := by
    rcases lt_or_gt_of_ne hne_unit with hlt | hgt
    · have hζ₁_pos : 0 < ‖ζ₁‖ := by
        by_contra hle
        have hn0 : ‖ζ₁‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
        simp [hn0] at hnorm_prod
      refine ⟨ζ₂, ?_, ?_⟩
      · nlinarith [norm_nonneg ζ₂]
      · have hinv : ζ₂⁻¹ = ζ₁ := inv_eq_of_mul_eq_one_right (by rw [mul_comm, hmul])
        rw [hinv, add_comm, hsum]
    · refine ⟨ζ₁, hgt, ?_⟩
      have hinv : ζ₁⁻¹ = ζ₂ := inv_eq_of_mul_eq_one_right hmul
      rw [hinv, hsum]
  obtain ⟨ζ, hζ_gt, hζ_sum⟩ := hexists
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  let u : ℝ := Real.log ‖ζ‖
  have hu : 0 < u := Real.log_pos hζ_gt
  let θ : ℝ := Complex.arg ζ
  have hθ_range : -Real.pi < θ ∧ θ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg ζ, Complex.arg_le_pi ζ⟩
  have hθ_ne0 : θ ≠ 0 := by
    intro h0
    have hζR : ζ = (‖ζ‖ : ℂ) := by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      simpa [θ, h0] using this.symm
    have him0 : (ζ + ζ⁻¹).im = 0 := by
      rw [hζR, ← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.ofReal_im]
    rw [hζ_sum] at him0
    have h2b : (2 * b).im = 2 * b.im := by simp [Complex.mul_im]
    exact hb_im (by linarith)
  have hθ_ne_pi : θ ≠ Real.pi := by
    intro hpi
    have hζR : ζ = -((‖ζ‖ : ℂ)) := by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      rw [show Complex.arg ζ = θ from rfl, hpi, Complex.exp_pi_mul_I, mul_neg_one] at this
      exact this.symm
    have him0 : (ζ + ζ⁻¹).im = 0 := by
      rw [hζR]; simp [Complex.add_im, Complex.inv_im, Complex.neg_im, Complex.ofReal_im]
    rw [hζ_sum] at him0
    have h2b : (2 * b).im = 2 * b.im := by simp [Complex.mul_im]
    exact hb_im (by linarith)
  let v : ℝ := if 0 < θ then θ else θ + 2 * Real.pi
  have hv_bounds : 0 < v ∧ v < 2 * Real.pi := by
    dsimp [v]
    split_ifs with hpos
    · exact ⟨hpos, lt_of_le_of_lt hθ_range.2 (by linarith [Real.pi_pos])⟩
    · have hlt : θ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hθ_ne0
      exact ⟨by linarith [hθ_range.1, Real.pi_pos], by linarith⟩
  let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have hw_strip : w ∈ strip := by
    change 0 < w.re ∧ 0 < w.im ∧ w.im < 2 * Real.pi
    have hre : w.re = u := by simp [w]
    have him : w.im = v := by simp [w]
    rw [hre, him]
    exact ⟨hu, hv_bounds.1, hv_bounds.2⟩
  have hexp_w : Complex.exp w = ζ := by
    dsimp [w]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
    have hexp_v : Complex.exp ((v : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp [v]
      split_ifs
      · rfl
      · push_cast
        rw [add_mul, Complex.exp_add,
          show (2 * (Real.pi : ℂ)) * Complex.I = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp_v]
    exact Complex.norm_mul_exp_arg_mul_I ζ
  have hPhi : Phi w = z := by
    unfold Phi
    rw [Complex.cosh, Complex.exp_neg, hexp_w]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    calc 2 * ((1 + (ζ + ζ⁻¹) / 2) / 2)
        = 1 + (ζ + ζ⁻¹) / 2 := by ring
      _ = 1 + (2 * b) / 2 := by rw [hζ_sum]
      _ = 2 * z := by dsimp [b]; ring
  exact ⟨w, hw_strip, hPhi⟩

private lemma E2_eq_elliptic {t : ℝ} (_ht : 0 ≤ t) :
    E2 t 0 1 = (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) := by
  have hderiv : ∀ w ∈ strip,
      HasFDerivWithinAt Phi
        (((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) strip w := by
    intro w _
    have hd : HasDerivAt Phi (Complex.sinh w / 2) w := by
      unfold Phi
      simpa using ((Complex.hasDerivAt_cosh w).const_add (1 : ℂ)).div_const (2 : ℂ)
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℂ)) measurableSet_strip hderiv injOn_Phi_strip
    (fun z => ENNReal.ofReal (f2 t 0 1 z))
  have hae : (Phi '' strip : Set ℂ) =ᵐ[volume] Set.univ := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by simp, ?_⟩
    apply measure_mono_null (t := {z : ℂ | z.im = 0})
    · intro z hz
      rw [Set.mem_diff] at hz
      by_contra hne
      exact hz.2 (phi_strip_covers_im_ne_zero hne)
    · exact volume_complex_im_zero
  have hfull : ∫⁻ z in Phi '' strip, ENNReal.ofReal (f2 t 0 1 z) =
      ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := by
    rw [MeasureTheory.setLIntegral_congr hae, MeasureTheory.setLIntegral_univ]
  have hval : ∀ w ∈ strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) =
      ENNReal.ofReal (gEll t w.re w.im) := by
    intro w hw
    have hw_eq : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
    obtain ⟨hn1, hn2, hdet, hne1, hne2⟩ := elliptic_identities (u := w.re) (v := w.im) hw.1
    rw [hw_eq] at hn1 hn2 hdet hne1 hne2
    rw [det_complex_smul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [hdet]
    unfold f2 gEll
    rw [hw_eq, sub_zero]
    have hcomb : (1 : ℂ) / Phi w + (t : ℂ) * (1 / (Phi w - 1)) =
        ((Phi w - 1) + (t : ℂ) * Phi w) / (Phi w * (Phi w - 1)) := by
      field_simp [hne1, hne2]
    rw [hcomb]
    simp only [norm_div, norm_mul, norm_one]
    have hn1_pos : ‖Phi w‖ ≠ 0 := norm_ne_zero_iff.mpr hne1
    have hn2_pos : ‖Phi w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr hne2
    have hring : ‖Phi w‖ * ‖Phi w - 1‖ *
        (1 / ‖Phi w‖ + t * (1 / ‖Phi w - 1‖) -
          ‖Phi w - 1 + (t : ℂ) * Phi w‖ / (‖Phi w‖ * ‖Phi w - 1‖)) =
        ‖Phi w - 1‖ + t * ‖Phi w‖ - ‖Phi w - 1 + (t : ℂ) * Phi w‖ := by
      field_simp [hn1_pos, hn2_pos]
    rw [hring, hn1, hn2]
    ring
  have hstrip_eq : ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) := by
    have mp := Complex.volume_preserving_equiv_real_prod
    have hmeq : ∀ w : ℂ, Complex.measurableEquivRealProd w = (w.re, w.im) := fun _ => rfl
    have hpre : Complex.measurableEquivRealProd ⁻¹'
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = strip := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, hmeq]
      rfl
    have h1 : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t p.1 p.2) =
        ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := by
      rw [← hpre]
      exact (mp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).symm
    rw [← h1]
    have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2)) := by
      unfold gEll Phi
      fun_prop
    exact MeasureTheory.setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
      hmeas.aemeasurable
  unfold E2
  rw [← hfull, hcov, MeasureTheory.setLIntegral_congr_fun measurableSet_strip hval, hstrip_eq]

private lemma integral_cos_sin_eq {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-1 : ℝ) 1)) :
    (∫ θ in (0 : ℝ)..Real.pi, h (Real.cos θ) * Real.sin θ) = ∫ x in (-1 : ℝ)..1, h x := by
  let clamp : ℝ → ℝ := fun x => max (-1) (min x 1)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc (-1 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hclamp_eq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, clamp x = x := fun x hx => by
    dsimp [clamp]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  let h₀ : ℝ → ℝ := fun x => h (clamp x)
  have hh₀_cont : Continuous h₀ := hh.comp_continuous hclamp_cont hclamp_mem
  let F : ℝ → ℝ := fun x => ∫ t in (-1 : ℝ)..x, h₀ t
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (h₀ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hh₀_cont.intervalIntegrable _ _)
      (hh₀_cont.stronglyMeasurableAtFilter _ _) hh₀_cont.continuousAt
  have hcomp_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => -F (Real.cos t)) (h₀ (Real.cos θ) * Real.sin θ) θ := by
    intro θ _
    have hd := ((hF_deriv (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).neg
    refine hd.congr_deriv ?_
    ring
  have hint_l : IntervalIntegrable (fun θ => h₀ (Real.cos θ) * Real.sin θ) volume 0 Real.pi :=
    ((hh₀_cont.comp Real.continuous_cos).mul Real.continuous_sin).intervalIntegrable _ _
  have hl : (∫ θ in (0 : ℝ)..Real.pi, h₀ (Real.cos θ) * Real.sin θ) =
      (-F (Real.cos Real.pi)) - (-F (Real.cos 0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint_l
  rw [Real.cos_pi, Real.cos_zero] at hl
  have hF0 : F (-1) = 0 := intervalIntegral.integral_same
  have hcongr1 : ∫ θ in (0 : ℝ)..Real.pi, h (Real.cos θ) * Real.sin θ =
      ∫ θ in (0 : ℝ)..Real.pi, h₀ (Real.cos θ) * Real.sin θ := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp [h₀]
    rw [hclamp_eq (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
  have hcongr2 : ∫ x in (-1 : ℝ)..1, h x = ∫ x in (-1 : ℝ)..1, h₀ x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    dsimp [h₀]
    rw [hclamp_eq x hx]
  rw [hcongr1, hcongr2, hl, hF0]
  dsimp [F]
  ring

private lemma lintegral_r_div_sqrt_one_sub_sq {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫⁻ r in Set.Ioo |s| 1, ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) =
      ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) := by
  have hs_abs : |s| < 1 := abs_lt.mpr hs
  have hs_nn : 0 ≤ |s| := abs_nonneg s
  have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
  let M : ℕ → ℝ := fun k => max (|s| + (1 - |s|) / 2) (1 - 1 / ((k : ℝ) + 3))
  have hM_lt : ∀ k : ℕ, M k < 1 := fun k => by
    dsimp [M]
    refine max_lt (by linarith) ?_
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    linarith [div_pos one_pos hk3]
  have hM_gt : ∀ k : ℕ, |s| < M k := fun k => by
    dsimp [M]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_mono : Monotone M := fun a b hab => by
    dsimp [M]
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    have ha : (0 : ℝ) < (a : ℝ) + 3 := by positivity
    have hle : (a : ℝ) + 3 ≤ (b : ℝ) + 3 := by gcongr
    have hdiv : 1 / ((b : ℝ) + 3) ≤ 1 / ((a : ℝ) + 3) := one_div_le_one_div_of_le ha hle
    linarith
  have hunion : (⋃ k : ℕ, Set.Ioo |s| (M k)) = Set.Ioo |s| 1 := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨h1, h2.trans (hM_lt k)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - r))
      refine ⟨k, h1, ?_⟩
      have h1r : 0 < 1 - r := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have hdk : 1 / ((k : ℝ) + 3) < 1 - r := by
        rw [div_lt_iff₀ hk_pos]
        have : 1 < (k : ℝ) * (1 - r) := (div_lt_iff₀ h1r).mp hk
        nlinarith
      dsimp [M]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hval_k : ∀ k : ℕ,
      ∫⁻ r in Set.Ioo |s| (M k), ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) =
        ENNReal.ofReal (Real.sqrt (1 - s ^ 2) - Real.sqrt (1 - M k ^ 2)) := by
    intro k
    have hMk_le : |s| ≤ M k := (hM_gt k).le
    have hMk_lt : M k < 1 := hM_lt k
    have hpos_den : ∀ r ∈ Set.uIcc |s| (M k), 0 < 1 - r ^ 2 := fun r hr => by
      rw [Set.uIcc_of_le hMk_le] at hr
      have hr_nn : 0 ≤ r := hs_nn.trans hr.1
      have hr_lt1 : r < 1 := hr.2.trans_lt hMk_lt
      nlinarith
    have hderiv : ∀ r ∈ Set.uIcc |s| (M k),
        HasDerivAt (fun x => -Real.sqrt (1 - x ^ 2)) (r / Real.sqrt (1 - r ^ 2)) r := by
      intro r hr
      have hp := hpos_den r hr
      have hlin : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * r) r := by
        simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hsqd := (hlin.sqrt hp.ne').neg
      refine hsqd.congr_deriv ?_
      have hsp : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hp
      field_simp [hsp.ne']
    have hcont : ContinuousOn (fun r => r / Real.sqrt (1 - r ^ 2)) (Set.Icc |s| (M k)) := by
      intro r hr
      have hp := hpos_den r (by rw [Set.uIcc_of_le hMk_le]; exact hr)
      exact (continuousAt_id.div
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2)))
        (Real.sqrt_pos.mpr hp).ne').continuousWithinAt
    have hint : IntervalIntegrable (fun r => r / Real.sqrt (1 - r ^ 2)) volume |s| (M k) :=
      hcont.intervalIntegrable_of_Icc hMk_le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hsq] at hftc
    have hint_oo : IntegrableOn (fun r => r / Real.sqrt (1 - r ^ 2)) (Set.Ioo |s| (M k)) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hnn_oo : 0 ≤ᵐ[volume.restrict (Set.Ioo |s| (M k))] fun r => r / Real.sqrt (1 - r ^ 2) := by
      change ∀ᵐ r ∂volume.restrict (Set.Ioo |s| (M k)), 0 ≤ r / Real.sqrt (1 - r ^ 2)
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun r hr => ?_
      exact div_nonneg (hs_nn.trans hr.1.le) (Real.sqrt_nonneg _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_oo hnn_oo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hMk_le, hftc]
    congr 1; ring
  have hsup_eq : ∫⁻ r in Set.Ioo |s| 1, ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) =
      ⨆ k : ℕ, ∫⁻ r in Set.Ioo |s| (M k), ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) := by
    let g : ℕ → ℝ → ℝ≥0∞ := fun k r =>
      (Set.Ioo |s| (M k)).indicator (fun x => ENNReal.ofReal (x / Real.sqrt (1 - x ^ 2))) r
    have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k =>
      (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (x / Real.sqrt (1 - x ^ 2)))).indicator
        measurableSet_Ioo
    have hg_mono : Monotone g := fun a b hab r =>
      Set.indicator_le_indicator_of_subset
        (Set.Ioo_subset_Ioo_right (hM_mono hab)) (fun _ => bot_le) r
    have hpt : ∀ r : ℝ,
        (Set.Ioo |s| 1).indicator (fun x => ENNReal.ofReal (x / Real.sqrt (1 - x ^ 2))) r =
          ⨆ k : ℕ, g k r := by
      intro r
      apply le_antisymm
      · by_cases hr : r ∈ Set.Ioo |s| 1
        · rw [Set.indicator_of_mem hr]
          have hr_u : r ∈ ⋃ k : ℕ, Set.Ioo |s| (M k) := by rw [hunion]; exact hr
          rcases Set.mem_iUnion.mp hr_u with ⟨k, hk⟩
          exact le_trans (by dsimp [g]; rw [Set.indicator_of_mem hk]) (le_iSup (fun m => g m r) k)
        · rw [Set.indicator_of_notMem hr]; exact bot_le
      · exact iSup_le fun k => by
          dsimp [g]
          exact Set.indicator_le_indicator_of_subset
            (Set.Ioo_subset_Ioo_right (hM_lt k).le) (fun _ => bot_le) r
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
      show (fun r => (Set.Ioo |s| 1).indicator
          (fun x => ENNReal.ofReal (x / Real.sqrt (1 - x ^ 2))) r) =
        (fun r => ⨆ k : ℕ, g k r) from funext hpt,
      MeasureTheory.lintegral_iSup hg_meas hg_mono]
    exact iSup_congr fun k => MeasureTheory.lintegral_indicator measurableSet_Ioo _
  rw [hsup_eq]
  simp_rw [hval_k]
  apply le_antisymm
  · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg (1 - M k ^ 2)])
  · have htend : Filter.Tendsto (fun k : ℕ =>
        ENNReal.ofReal (Real.sqrt (1 - s ^ 2) - Real.sqrt (1 - M k ^ 2)))
        Filter.atTop (𝓝 (ENNReal.ofReal (Real.sqrt (1 - s ^ 2)))) := by
      have hM_lim : Filter.Tendsto M Filter.atTop (𝓝 (1 : ℝ)) := by
        refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
        · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / (1 - a))
          refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩
          have h1a : 0 < 1 - a := by linarith
          have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
          have hk_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          have hdk : 1 / ((k : ℝ) + 3) < 1 - a := by
            rw [div_lt_iff₀ hk_pos]
            have : 1 < (k₀ : ℝ) * (1 - a) := (div_lt_iff₀ h1a).mp hk₀
            nlinarith
          dsimp [M]
          exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
        · exact Filter.Eventually.of_forall fun k => (hM_lt k).trans hb
      have hs_lim : Filter.Tendsto (fun k : ℕ => Real.sqrt (1 - s ^ 2) - Real.sqrt (1 - M k ^ 2))
          Filter.atTop (𝓝 (Real.sqrt (1 - s ^ 2))) := by
        have h1_lim : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - M k ^ 2) Filter.atTop (𝓝 (0 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hM_lim.pow 2)
        have hsq_lim : Filter.Tendsto (fun k : ℕ => Real.sqrt (1 - M k ^ 2)) Filter.atTop (𝓝 (0 : ℝ)) := by
          have hc := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h1_lim
          simpa [Function.comp_def, Real.sqrt_zero] using hc
        simpa using (tendsto_const_nhds (x := Real.sqrt (1 - s ^ 2))).sub hsq_lim
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs_lim
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun k =>
      le_iSup (fun m : ℕ => ENNReal.ofReal (Real.sqrt (1 - s ^ 2) - Real.sqrt (1 - M m ^ 2))) k)

end ExactEllipticAndSymmetry

section Lemma7_1

private lemma cauchy_schwarz_disk_sub {c η σ x r y : ℝ}
    (hc : 1 < c) (hunit : η ^ 2 + σ ^ 2 = 1) (hx : x ^ 2 + y ^ 2 ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < c - η * x - r * σ * y := by
  have h1 : (η * x + r * σ * y) ^ 2 ≤ (η ^ 2 + (r * σ) ^ 2) * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (η * y - r * σ * x)]
  have h2 : η ^ 2 + (r * σ) ^ 2 ≤ 1 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg σ]
  have h3 : (η * x + r * σ * y) ^ 2 ≤ 1 := h1.trans (by nlinarith)
  have h4 : η * x + r * σ * y < c := by nlinarith
  linarith

private lemma disk_rot_symm {c η σ r : ℝ} (hc : 1 < c) (hσ : 0 < σ)
    (hunit : η ^ 2 + σ ^ 2 = 1) (hr0 : 0 < r) (hr1 : r < 1) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - r * z.im)) ≤
      ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - η * z.re - r * σ * z.im)) := by
  let ρ : ℝ := Real.sqrt (η ^ 2 + r ^ 2 * σ ^ 2)
  have hρ_sq : ρ ^ 2 = η ^ 2 + r ^ 2 * σ ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_ge_r : r ≤ ρ := by
    rw [← Real.sqrt_sq hr0.le]
    apply Real.sqrt_le_sqrt
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [show η ^ 2 + r ^ 2 * σ ^ 2 - r ^ 2 = (1 - r ^ 2) * η ^ 2 by
      linear_combination r ^ 2 * hunit]
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hr0 hρ_ge_r
  have hρ_lt1 : ρ < 1 := by
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hlt : η ^ 2 + r ^ 2 * σ ^ 2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr hr2_lt) (sq_pos_of_pos hσ)]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  let u₀ : ℂ := ((r * σ / ρ : ℝ) : ℂ) + ((η / ρ : ℝ) : ℂ) * Complex.I
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [u₀]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, zero_add]
      field_simp [hρ_pos.ne']
      linarith [hρ_sq]
    nlinarith [norm_nonneg u₀]
  let T : ℂ → ℂ := fun z => u₀ * z
  have hT_img : T '' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext w
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [T, norm_mul, hu₀_norm] using hz
    · intro hw
      refine ⟨u₀⁻¹ * w, ?_, ?_⟩
      · have hinv_n : ‖u₀⁻¹‖ = 1 := by rw [norm_inv, hu₀_norm, inv_one]
        simpa [norm_mul, hinv_n] using hw
      · have hu₀_ne : u₀ ≠ 0 := norm_pos_iff.mp (by rw [hu₀_norm]; norm_num)
        dsimp [T]
        rw [← mul_assoc, mul_inv_cancel₀ hu₀_ne, one_mul]
  have hT_inj : Set.InjOn T (Metric.ball (0 : ℂ) 1) := by
    have hu₀_ne : u₀ ≠ 0 := norm_pos_iff.mp (by rw [hu₀_norm]; norm_num)
    intro x _ y _ hxy
    exact mul_left_cancel₀ hu₀_ne hxy
  have hT_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasFDerivWithinAt T ((u₀ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
        (Metric.ball (0 : ℂ) 1) z := by
    intro z _
    have hd : HasDerivAt T u₀ z := by simpa [T, mul_one] using (hasDerivAt_id z).const_mul u₀
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℂ)) measurableSet_ball hT_deriv hT_inj
    (fun w => ENNReal.ofReal (1 / (c - ρ * w.im)))
  rw [hT_img] at hcov
  have hrot : ∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - ρ * w.im)) =
      ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - η * z.re - r * σ * z.im)) := by
    rw [hcov]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_ball fun z _ => ?_
    rw [det_complex_smul, hu₀_norm, one_pow, abs_one, ENNReal.ofReal_one, one_mul]
    have him : (T z).im = (r * σ / ρ) * z.im + (η / ρ) * z.re := by
      dsimp [T, u₀]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, zero_add]
      ring
    have hden : c - ρ * (T z).im = c - η * z.re - r * σ * z.im := by
      rw [him]; field_simp [hρ_pos.ne']; ring
    rw [hden]
  have hsymm : ∀ a : ℝ, 0 ≤ a → a < 1 →
      2 * ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - a * z.im)) =
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (2 * c / (c ^ 2 - a ^ 2 * z.im ^ 2)) := by
    intro a ha0 ha1
    have mp := Measure.measurePreserving_neg (volume : Measure ℂ)
    have emb := (MeasurableEquiv.neg ℂ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
      ext z; simp [Metric.mem_ball, dist_zero_right]
    have hneg : ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c + a * z.im)) =
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - a * z.im)) := by
      have h1 := mp.setLIntegral_comp_preimage_emb emb
        (fun z : ℂ => ENNReal.ofReal (1 / (c - a * z.im))) (Metric.ball (0 : ℂ) 1)
      rw [hpre] at h1
      simpa [MeasurableEquiv.neg, Complex.neg_im, mul_neg, sub_neg_eq_add] using h1
    have htwo : 2 * ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - a * z.im)) =
        (∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - a * z.im))) +
          ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c + a * z.im)) := by
      rw [hneg, two_mul]
    rw [htwo, ← MeasureTheory.lintegral_add_left (by fun_prop)]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have him_abs : |z.im| < 1 := (Complex.abs_im_le_norm z).trans_lt hz1
    have h1 : 0 < c - a * z.im := by nlinarith [(abs_lt.mp him_abs).1, (abs_lt.mp him_abs).2]
    have h2 : 0 < c + a * z.im := by nlinarith [(abs_lt.mp him_abs).1, (abs_lt.mp him_abs).2]
    have h12 : c ^ 2 - a ^ 2 * z.im ^ 2 ≠ 0 := by nlinarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp [h1.ne', h2.ne', h12]
    ring
  rw [← hrot]
  have h1 := hsymm r hr0.le hr1
  have h2 := hsymm ρ hρ_pos.le hρ_lt1
  have hmono : ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (2 * c / (c ^ 2 - r ^ 2 * z.im ^ 2)) ≤
      ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (2 * c / (c ^ 2 - ρ ^ 2 * z.im ^ 2)) := by
    refine MeasureTheory.setLIntegral_mono' measurableSet_ball fun z hz => ?_
    apply ENNReal.ofReal_le_ofReal
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have him_abs : |z.im| < 1 := (Complex.abs_im_le_norm z).trans_lt hz1
    have hzim2 : z.im ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp him_abs).1, (abs_lt.mp him_abs).2]
    have hden1 : 0 < c ^ 2 - ρ ^ 2 * z.im ^ 2 := by nlinarith
    have hden2 : c ^ 2 - ρ ^ 2 * z.im ^ 2 ≤ c ^ 2 - r ^ 2 * z.im ^ 2 := by
      have hrρ : r ^ 2 ≤ ρ ^ 2 := by nlinarith
      nlinarith [sq_nonneg z.im]
    exact div_le_div_of_nonneg_left (by positivity) hden1 hden2
  have h2_le : 2 * ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - r * z.im)) ≤
      2 * ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - ρ * z.im)) := by
    rw [h1, h2]; exact hmono
  calc ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - r * z.im))
      = (2 : ENNReal)⁻¹ * (2 * ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - r * z.im))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (2 : ENNReal)⁻¹ * (2 * ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - ρ * z.im))) := by
        gcongr
    _ = ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - ρ * z.im)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private lemma K_eq_disk {c η₀ σ₀ : ℝ} (hc : 1 < c) (hσ₀ : 0 < σ₀) (hunit₀ : η₀ ^ 2 + σ₀ ^ 2 = 1) :
    ENNReal.ofReal Real.pi *
        ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin v ^ 2 / ((c - η₀ * Real.cos v) +
            Real.sqrt ((c - η₀ * Real.cos v) ^ 2 - σ₀ ^ 2 * Real.sin v ^ 2))) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) *
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - η₀ * z.re - r * σ₀ * z.im)) := by
  let K : ℝ → ℝ → ENNReal := fun η₁ σ₁ =>
    ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (Real.sin v ^ 2 / ((c - η₁ * Real.cos v) +
        Real.sqrt ((c - η₁ * Real.cos v) ^ 2 - σ₁ ^ 2 * Real.sin v ^ 2)))
  change ENNReal.ofReal Real.pi * K η₀ σ₀ = _
  have hK_body : ENNReal.ofReal Real.pi * K η₀ σ₀ =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) *
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - η₀ * z.re - r * σ₀ * z.im)) := by
    have hη₀_abs : |η₀| < 1 := by
      have hsq : η₀ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hσ₀]
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have hd_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < c - η₀ * x := fun x hx => by
      have : |η₀ * x| ≤ |η₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)
      linarith [(abs_le.mp this).2]
    have hdh_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < (c - η₀ * x) ^ 2 - σ₀ ^ 2 * (1 - x ^ 2) := by
      intro x hx
      have h1 : (η₀ * x + σ₀ * Real.sqrt (1 - x ^ 2)) ^ 2 ≤
          (η₀ ^ 2 + σ₀ ^ 2) * (x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2) := by
        nlinarith [sq_nonneg (η₀ * Real.sqrt (1 - x ^ 2) - σ₀ * x)]
      have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [Real.sq_sqrt hx2, hunit₀] at h1
      have hsum_sq : (η₀ * x) ^ 2 + σ₀ ^ 2 * (1 - x ^ 2) ≤ 1 := by
        have hx21 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        nlinarith [sq_nonneg x]
      have hd := hd_pos x hx
      have hηx : |η₀ * x| < 1 := lt_of_le_of_lt (by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)) hη₀_abs
      have hcx : 1 - x ^ 2 ≥ 0 := hx2
      have hcs : (|η₀ * x| + σ₀ * Real.sqrt (1 - x ^ 2)) ^ 2 ≤
          (η₀ ^ 2 + σ₀ ^ 2) * (x ^ 2 + (1 - x ^ 2)) := by
        have hs2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hx2
        have habs_mul : |η₀ * x| = |η₀| * |x| := abs_mul η₀ x
        rw [habs_mul]
        nlinarith [sq_nonneg (|η₀| * Real.sqrt (1 - x ^ 2) - σ₀ * |x|), sq_abs η₀, sq_abs x, hs2]
      rw [hunit₀] at hcs
      have hsum_lt : σ₀ * Real.sqrt (1 - x ^ 2) < c - η₀ * x := by
        have h1' : |η₀ * x| + σ₀ * Real.sqrt (1 - x ^ 2) ≤ 1 := by
          nlinarith [abs_nonneg (η₀ * x), mul_nonneg hσ₀.le (Real.sqrt_nonneg (1 - x ^ 2))]
        have hlex : η₀ * x ≤ |η₀ * x| := le_abs_self (η₀ * x)
        linarith
      have hnn_h : 0 ≤ σ₀ * Real.sqrt (1 - x ^ 2) := mul_nonneg hσ₀.le (Real.sqrt_nonneg _)
      have hsq_lt : σ₀ ^ 2 * (1 - x ^ 2) < (c - η₀ * x) ^ 2 := by
        have hsq : (σ₀ * Real.sqrt (1 - x ^ 2)) ^ 2 = σ₀ ^ 2 * (1 - x ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hx2]
        nlinarith
      linarith
    have hK_x : K η₀ σ₀ = ∫⁻ x in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (1 - x ^ 2) / ((c - η₀ * x) +
          Real.sqrt ((c - η₀ * x) ^ 2 - σ₀ ^ 2 * (1 - x ^ 2)))) := by
      let fx : ℝ → ℝ := fun x =>
        Real.sqrt (1 - x ^ 2) / ((c - η₀ * x) +
          Real.sqrt ((c - η₀ * x) ^ 2 - σ₀ ^ 2 * (1 - x ^ 2)))
      have hfx_cont : ContinuousOn fx (Set.Icc (-1 : ℝ) 1) := by
        intro x hx
        have hden : (c - η₀ * x) + Real.sqrt ((c - η₀ * x) ^ 2 - σ₀ ^ 2 * (1 - x ^ 2)) ≠ 0 :=
          (add_pos_of_pos_of_nonneg (hd_pos x hx) (Real.sqrt_nonneg _)).ne'
        exact ((Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2))).div
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
            (Real.continuous_sqrt.continuousAt.comp
              (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2).sub
                (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2)))))) hden).continuousWithinAt
      have hcos_eq : ∫ v in (0 : ℝ)..Real.pi, fx (Real.cos v) * Real.sin v =
          ∫ x in (-1 : ℝ)..1, fx x := integral_cos_sin_eq hfx_cont
      have htrig : ∫ v in (0 : ℝ)..Real.pi,
          Real.sin v ^ 2 / ((c - η₀ * Real.cos v) +
            Real.sqrt ((c - η₀ * Real.cos v) ^ 2 - σ₀ ^ 2 * Real.sin v ^ 2)) =
          ∫ v in (0 : ℝ)..Real.pi, fx (Real.cos v) * Real.sin v := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hv
        have hsin_nn : 0 ≤ Real.sin v := Real.sin_nonneg_of_mem_Icc hv
        have hsq : 1 - Real.cos v ^ 2 = Real.sin v ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq v]
        dsimp [fx]
        rw [hsq, Real.sqrt_sq hsin_nn]
        ring
      have hint_v : IntegrableOn (fun v => Real.sin v ^ 2 / ((c - η₀ * Real.cos v) +
          Real.sqrt ((c - η₀ * Real.cos v) ^ 2 - σ₀ ^ 2 * Real.sin v ^ 2)))
          (Set.Ioo 0 Real.pi) volume := by
        have hcont_v : ContinuousOn (fun v => Real.sin v ^ 2 / ((c - η₀ * Real.cos v) +
            Real.sqrt ((c - η₀ * Real.cos v) ^ 2 - σ₀ ^ 2 * Real.sin v ^ 2)))
            (Set.Icc 0 Real.pi) := by
          intro v _
          have hmem : Real.cos v ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos v, Real.cos_le_one v⟩
          have hd := hd_pos (Real.cos v) hmem
          have hden : (c - η₀ * Real.cos v) + Real.sqrt ((c - η₀ * Real.cos v) ^ 2 - σ₀ ^ 2 * Real.sin v ^ 2) ≠ 0 :=
            (add_pos_of_pos_of_nonneg hd (Real.sqrt_nonneg _)).ne'
          exact ((Real.continuous_sin.continuousAt.pow 2).div
            ((continuousAt_const.sub (continuousAt_const.mul Real.continuous_cos.continuousAt)).add
              (Real.continuous_sqrt.continuousAt.comp
                (((continuousAt_const.sub (continuousAt_const.mul Real.continuous_cos.continuousAt)).pow 2).sub
                  (continuousAt_const.mul (Real.continuous_sin.continuousAt.pow 2))))) hden).continuousWithinAt
        exact hcont_v.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hnn_v : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] (fun v =>
          Real.sin v ^ 2 / ((c - η₀ * Real.cos v) +
            Real.sqrt ((c - η₀ * Real.cos v) ^ 2 - σ₀ ^ 2 * Real.sin v ^ 2))) := by
        change ∀ᵐ v ∂volume.restrict (Set.Ioo 0 Real.pi),
          0 ≤ Real.sin v ^ 2 / ((c - η₀ * Real.cos v) +
            Real.sqrt ((c - η₀ * Real.cos v) ^ 2 - σ₀ ^ 2 * Real.sin v ^ 2))
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun v hv => ?_
        have hmem : Real.cos v ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos v, Real.cos_le_one v⟩
        exact div_nonneg (sq_nonneg _) (add_nonneg (hd_pos _ hmem).le (Real.sqrt_nonneg _))
      have hint_x : IntegrableOn fx (Set.Ioo (-1 : ℝ) 1) volume :=
        hfx_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hnn_x : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fx := by
        change ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ fx x
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun x hx => ?_
        exact div_nonneg (Real.sqrt_nonneg _)
          (add_nonneg (hd_pos x (Set.Ioo_subset_Icc_self hx)).le (Real.sqrt_nonneg _))
      dsimp [K]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_v hnn_v,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le Real.pi_pos.le,
        htrig, hcos_eq,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_x hnn_x]
    have hinner_x : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.sqrt (1 - x ^ 2) / ((c - η₀ * x) +
          Real.sqrt ((c - η₀ * x) ^ 2 - σ₀ ^ 2 * (1 - x ^ 2)))) =
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) *
          ∫⁻ y in Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)),
            ENNReal.ofReal (1 / (c - η₀ * x - r * σ₀ * y)) := by
      intro x hx
      let d : ℝ := c - η₀ * x
      let h : ℝ := σ₀ * Real.sqrt (1 - x ^ 2)
      have hx_cc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
      have hd0 : 0 < d := hd_pos x hx_cc
      have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hh0 : 0 < h := mul_pos hσ₀ (Real.sqrt_pos.mpr hx1)
      have hdh : |h| < d := by
        rw [abs_of_pos hh0]
        have hdh2 := hdh_pos x hx_cc
        have hh2 : h ^ 2 = σ₀ ^ 2 * (1 - x ^ 2) := by
          dsimp [h]; rw [mul_pow, Real.sq_sqrt hx1.le]
        nlinarith
      have hpoisson := integral_sin_sq_div_add_cos (A := d) (B := -h) (by simpa [abs_neg] using hdh)
      have hsym_pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 / (d + (-h) * Real.cos φ) =
          2 * ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 2 / (d - h * Real.cos φ) := by
        have hden : ∀ φ : ℝ, 0 < d - h * Real.cos φ := fun φ => by
          have : |h * Real.cos φ| ≤ |h| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)
          linarith [(abs_le.mp this).2]
        have hcont : Continuous (fun φ => Real.sin φ ^ 2 / (d - h * Real.cos φ)) :=
          (by fun_prop : Continuous _).div (by fun_prop) (fun φ => (hden φ).ne')
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
          (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun φ => Real.sin φ ^ 2 / (d - h * Real.cos φ)) (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
        simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
        have hsym2 : ∫ φ in Real.pi..(2 * Real.pi), Real.sin φ ^ 2 / (d - h * Real.cos φ) =
            ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 2 / (d - h * Real.cos φ) := by
          rw [← hcomp]
          refine intervalIntegral.integral_congr fun φ _ => ?_
          have hs' : Real.sin (2 * Real.pi - φ) = -Real.sin φ := by
            rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
          have hc' : Real.cos (2 * Real.pi - φ) = Real.cos φ := by
            rw [Real.cos_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
          rw [hs', hc', neg_sq]
        have hcongr : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 / (d + (-h) * Real.cos φ) =
            ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 / (d - h * Real.cos φ) := by
          refine intervalIntegral.integral_congr fun φ _ => ?_; ring
        rw [hcongr, ← hsp, hsym2, two_mul]
      have hs_cont : ContinuousOn (fun s : ℝ => Real.sqrt (1 - s ^ 2) / (d - h * s)) (Set.Icc (-1 : ℝ) 1) := by
        intro s hs
        have hds : 0 < d - h * s := by
          have : |h * s| ≤ |h| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hs)
          linarith [(abs_le.mp this).2]
        exact ((Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2))).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hds.ne').continuousWithinAt
      have hs_int : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 2 / (d - h * Real.cos φ) =
          ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) / (d - h * s) := by
        rw [← integral_cos_sin_eq hs_cont]
        refine intervalIntegral.integral_congr fun φ hφ => ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hφ
        have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc hφ
        have hsq : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq φ]
        rw [hsq, Real.sqrt_sq hsin_nn]; ring
      have hpi_d : Real.pi / (d + Real.sqrt (d ^ 2 - h ^ 2)) =
          ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) / (d - h * s) := by
        have hpow : (-h) ^ 2 = h ^ 2 := neg_sq h
        rw [hpow] at hpoisson
        rw [hsym_pi, hs_int] at hpoisson
        have hhalf : 2 * (Real.pi / (d + Real.sqrt (d ^ 2 - h ^ 2))) =
            2 * Real.pi / (d + Real.sqrt (d ^ 2 - h ^ 2)) := by ring
        linarith [hpoisson, hhalf]
      have hint_s : IntegrableOn (fun s : ℝ => Real.sqrt (1 - s ^ 2) / (d - h * s))
          (Set.Ioo (-1 : ℝ) 1) volume :=
        hs_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hnn_s : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
          (fun s : ℝ => Real.sqrt (1 - s ^ 2) / (d - h * s)) := by
        change ∀ᵐ s ∂volume.restrict (Set.Ioo (-1 : ℝ) 1), 0 ≤ Real.sqrt (1 - s ^ 2) / (d - h * s)
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun s hs => ?_
        have hds : 0 < d - h * s := by
          have : |h * s| ≤ |h| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_lt.mpr hs).le
          linarith [(abs_le.mp this).2]
        exact div_nonneg (Real.sqrt_nonneg _) hds.le
      have hLHS_eq : ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.sqrt (1 - x ^ 2) / ((c - η₀ * x) +
            Real.sqrt ((c - η₀ * x) ^ 2 - σ₀ ^ 2 * (1 - x ^ 2)))) =
          ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) *
            ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (Real.sqrt (1 - s ^ 2) / (d - h * s)) := by
        have hsq_h : d ^ 2 - h ^ 2 = (c - η₀ * x) ^ 2 - σ₀ ^ 2 * (1 - x ^ 2) := by
          dsimp [d, h]; rw [mul_pow, Real.sq_sqrt hx1.le]
        rw [← ENNReal.ofReal_mul Real.pi_pos.le,
          show Real.pi * (Real.sqrt (1 - x ^ 2) / ((c - η₀ * x) +
            Real.sqrt ((c - η₀ * x) ^ 2 - σ₀ ^ 2 * (1 - x ^ 2)))) =
            Real.sqrt (1 - x ^ 2) * (Real.pi / (d + Real.sqrt (d ^ 2 - h ^ 2))) by
            rw [hsq_h]; dsimp [d]; ring,
          ENNReal.ofReal_mul (Real.sqrt_nonneg _), hpi_d,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_s hnn_s]
      rw [hLHS_eq]
      let innerF : ℝ → ℝ → ENNReal := fun s r =>
        if r ∈ Set.Ioo (0 : ℝ) 1 ∧ |s| < r then
          ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) * ENNReal.ofReal (1 / (d - h * s))
        else 0
      have hinnerF_meas : Measurable (Function.uncurry innerF) := by
        have hm1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ |p.1| < p.2} :=
          (measurableSet_Ioo.preimage measurable_snd).inter
            (isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd).measurableSet
        refine Measurable.ite hm1 ?_ measurable_const
        exact ((by fun_prop : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (p.2 / Real.sqrt (1 - p.2 ^ 2)))).mul
          (by fun_prop : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (d - h * p.1)))))
      have hs_rewrite : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (1 - s ^ 2) / (d - h * s)) =
            ∫⁻ r in Set.Ioo (0 : ℝ) 1, innerF s r := by
        intro s hs
        have hds : 0 < d - h * s := by
          have : |h * s| ≤ |h| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_lt.mpr hs).le
          linarith [(abs_le.mp this).2, hdh]
        rw [div_eq_mul_inv, ← one_div, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← lintegral_r_div_sqrt_one_sub_sq hs, ← MeasureTheory.lintegral_indicator measurableSet_Ioo,
          ← MeasureTheory.lintegral_mul_const _ ((by fun_prop : Measurable _).indicator measurableSet_Ioo),
          ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
        refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
        dsimp only
        by_cases hr01 : r ∈ Set.Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hr01]
          by_cases hrs : |s| < r
          · have hmem : r ∈ Set.Ioo |s| 1 := ⟨hrs, hr01.2⟩
            rw [Set.indicator_of_mem hmem]
            simp only [innerF, if_pos (And.intro hr01 hrs)]
          · have hnmem : r ∉ Set.Ioo |s| 1 := fun hmem => hrs hmem.1
            have hnot : ¬ (r ∈ Set.Ioo (0 : ℝ) 1 ∧ |s| < r) := fun hmem => hrs hmem.2
            rw [Set.indicator_of_notMem hnmem, zero_mul]
            simp only [innerF, if_neg hnot]
        · have hnmem : r ∉ Set.Ioo |s| 1 := fun hmem => hr01 ⟨(abs_nonneg s).trans_lt hmem.1, hmem.2⟩
          rw [Set.indicator_of_notMem hr01, Set.indicator_of_notMem hnmem, zero_mul]
      have hswap : ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (Real.sqrt (1 - s ^ 2) / (d - h * s)) =
          ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ∫⁻ s in Set.Ioo (-1 : ℝ) 1, innerF s r := by
        rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hs_rewrite]
        exact MeasureTheory.lintegral_lintegral_swap hinnerF_meas.aemeasurable
      rw [hswap]
      have hpull_x : ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) *
            ∫⁻ r in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (-1 : ℝ) 1, innerF s r =
          ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) *
              ∫⁻ y in Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)),
                ENNReal.ofReal (1 / (c - η₀ * x - r * σ₀ * y)) := by
        have hm_r : Measurable (fun r : ℝ => ∫⁻ s in Set.Ioo (-1 : ℝ) 1, innerF s r) :=
          hinnerF_meas.lintegral_prod_left' (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
        rw [← MeasureTheory.lintegral_const_mul _ hm_r]
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hr0 : 0 < r := hr.1
        have hr1 : r < 1 := hr.2
        have hsqrt_r : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
        have hsqrt_x : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx1
        have hs_sub : ∀ s : ℝ, innerF s r = (Set.Ioo (-r) r).indicator
            (fun s => ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) * ENNReal.ofReal (1 / (d - h * s))) s := by
          intro s
          by_cases hsr : s ∈ Set.Ioo (-r) r
          · have habs : |s| < r := abs_lt.mpr hsr
            rw [Set.indicator_of_mem hsr]
            simp only [innerF, if_pos (And.intro hr habs)]
          · have habs : ¬ |s| < r := fun hh => hsr (abs_lt.mp hh)
            have hnot : ¬ (r ∈ Set.Ioo (0 : ℝ) 1 ∧ |s| < r) := fun hmem => habs hmem.2
            rw [Set.indicator_of_notMem hsr]
            simp only [innerF, if_neg hnot]
        have hsub_oo : Set.Ioo (-r) r ⊆ Set.Ioo (-1 : ℝ) 1 := fun s hs =>
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hs_int_eq : (∫⁻ s in Set.Ioo (-1 : ℝ) 1, innerF s r) =
            ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) *
              ∫⁻ s in Set.Ioo (-r) r, ENNReal.ofReal (1 / (d - h * s)) := by
          simp_rw [hs_sub]
          rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
            Set.indicator_indicator, Set.inter_eq_right.mpr hsub_oo,
            MeasureTheory.lintegral_indicator measurableSet_Ioo,
            MeasureTheory.lintegral_const_mul _ (by fun_prop)]
        let a : ℝ := Real.sqrt (1 - x ^ 2) / r
        have ha0 : 0 < a := div_pos hsqrt_x hr0
        have hint_s_r : IntegrableOn (fun s => 1 / (d - h * s)) (Set.Ioo (-r) r) volume := by
          have hcont_s : ContinuousOn (fun s => 1 / (d - h * s)) (Set.Icc (-r) r) := by
            intro s hs
            have hs1 : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
            have hds : 0 < d - h * s := by
              have : |h * s| ≤ |h| := by
                rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hs1)
              linarith [(abs_le.mp this).2]
            exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
              hds.ne').continuousWithinAt
          exact hcont_s.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        have hnn_s_r : 0 ≤ᵐ[volume.restrict (Set.Ioo (-r) r)] fun s => 1 / (d - h * s) := by
          change ∀ᵐ s ∂volume.restrict (Set.Ioo (-r) r), 0 ≤ 1 / (d - h * s)
          rw [ae_restrict_iff' measurableSet_Ioo]
          refine Filter.Eventually.of_forall fun s hs => ?_
          have hs1 : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hds : 0 < d - h * s := by
            have : |h * s| ≤ |h| := by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hs1)
            linarith [(abs_le.mp this).2]
          exact div_nonneg zero_le_one hds.le
        have hint_y : IntegrableOn (fun y => 1 / (c - η₀ * x - r * σ₀ * y))
            (Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2))) volume := by
          have hcont_y : ContinuousOn (fun y => 1 / (c - η₀ * x - r * σ₀ * y))
              (Set.Icc (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2))) := by
            intro y hy
            have hy2 : x ^ 2 + y ^ 2 ≤ 1 := by
              have habs : |y| ≤ Real.sqrt (1 - x ^ 2) := abs_le.mpr hy
              have hysq : y ^ 2 ≤ 1 - x ^ 2 := by
                rw [← sq_abs y, ← Real.sq_sqrt hx1.le]
                exact pow_le_pow_left₀ (abs_nonneg y) habs 2
              linarith
            have hden := cauchy_schwarz_disk_sub hc hunit₀ hy2 hr0.le hr1.le
            exact (continuousAt_const.div
              (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
              hden.ne').continuousWithinAt
          exact hcont_y.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        have hnn_y : 0 ≤ᵐ[volume.restrict (Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)))]
            fun y => 1 / (c - η₀ * x - r * σ₀ * y) := by
          change ∀ᵐ y ∂volume.restrict (Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2))), 0 ≤ 1 / (c - η₀ * x - r * σ₀ * y)
          rw [ae_restrict_iff' measurableSet_Ioo]
          refine Filter.Eventually.of_forall fun y hy => ?_
          have hy2 : x ^ 2 + y ^ 2 ≤ 1 := by
            have habs : |y| ≤ Real.sqrt (1 - x ^ 2) := abs_le.mpr (Set.Ioo_subset_Icc_self hy)
            have hysq : y ^ 2 ≤ 1 - x ^ 2 := by
              rw [← sq_abs y, ← Real.sq_sqrt hx1.le]
              exact pow_le_pow_left₀ (abs_nonneg y) habs 2
            linarith
          exact div_nonneg zero_le_one (cauchy_schwarz_disk_sub hc hunit₀ hy2 hr0.le hr1.le).le
        have hcomp_s : ∫ s in Set.Ioo (-r) r, 1 / (d - h * s) =
            (r / Real.sqrt (1 - x ^ 2)) *
              ∫ y in Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)),
                1 / (c - η₀ * x - r * σ₀ * y) := by
          have hs_rew : ∫ s in (-r)..r, 1 / (d - h * s) =
              ∫ s in (-r)..r, (fun y => 1 / (c - η₀ * x - r * σ₀ * y)) (a * s) := by
            refine intervalIntegral.integral_congr fun s _ => ?_
            dsimp [d, h, a]
            have hmul : r * σ₀ * (Real.sqrt (1 - x ^ 2) / r * s) = σ₀ * Real.sqrt (1 - x ^ 2) * s := by
              field_simp [hr0.ne']
            rw [hmul]
          have hlin := intervalIntegral.integral_comp_mul_left
            (fun y => 1 / (c - η₀ * x - r * σ₀ * y)) ha0.ne' (a := -r) (b := r)
          have hb1 : a * (-r) = -Real.sqrt (1 - x ^ 2) := by dsimp [a]; field_simp [hr0.ne']
          have hb2 : a * r = Real.sqrt (1 - x ^ 2) := by dsimp [a]; field_simp [hr0.ne']
          rw [hb1, hb2, show a⁻¹ = r / Real.sqrt (1 - x ^ 2) by dsimp [a]; field_simp [hr0.ne', hsqrt_x.ne']] at hlin
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith), hs_rew, hlin, smul_eq_mul,
            intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hs_enn_scale : ∫⁻ s in Set.Ioo (-r) r, ENNReal.ofReal (1 / (d - h * s)) =
            ENNReal.ofReal (r / Real.sqrt (1 - x ^ 2)) *
              ∫⁻ y in Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)),
                ENNReal.ofReal (1 / (c - η₀ * x - r * σ₀ * y)) := by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_s_r hnn_s_r, hcomp_s,
            ENNReal.ofReal_mul (by positivity),
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_y hnn_y]
        rw [hs_int_eq, hs_enn_scale]
        have hfac : ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) *
              (ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) * ENNReal.ofReal (r / Real.sqrt (1 - x ^ 2))) =
            ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ r / Real.sqrt (1 - r ^ 2)),
            ← ENNReal.ofReal_mul hsqrt_x.le]
          congr 1
          field_simp [hsqrt_x.ne', hsqrt_r.ne']
        calc ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) *
              (ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) *
                (ENNReal.ofReal (r / Real.sqrt (1 - x ^ 2)) *
                  ∫⁻ y in Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)),
                    ENNReal.ofReal (1 / (c - η₀ * x - r * σ₀ * y))))
            = (ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) *
                (ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) * ENNReal.ofReal (r / Real.sqrt (1 - x ^ 2)))) *
                ∫⁻ y in Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)),
                  ENNReal.ofReal (1 / (c - η₀ * x - r * σ₀ * y)) := by ring
          _ = ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) * _ := by rw [hfac]
      exact hpull_x
    have hK_total : ENNReal.ofReal Real.pi * K η₀ σ₀ =
        ∫⁻ x in Set.Ioo (-1 : ℝ) 1,
          ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) *
              ∫⁻ y in Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)),
                ENNReal.ofReal (1 / (c - η₀ * x - r * σ₀ * y)) := by
      rw [hK_x, ← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
      exact MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hinner_x
    let innerY : (ℝ × ℝ) × ℝ → ENNReal := fun q =>
      if q.1.1 ^ 2 + q.2 ^ 2 < 1 then
        ENNReal.ofReal (1 / (c - η₀ * q.1.1 - q.1.2 * σ₀ * q.2))
      else 0
    have hinnerY_meas : Measurable innerY := by
      have hm_set : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 ^ 2 + q.2 ^ 2 < 1} :=
        isOpen_lt (((continuous_fst.comp continuous_fst).pow 2).add (continuous_snd.pow 2))
          continuous_const |>.measurableSet
      exact Measurable.ite hm_set (by fun_prop) measurable_const
    have hG_xr_meas : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.2 ^ 2 / Real.sqrt (1 - p.2 ^ 2)) * ∫⁻ y : ℝ, innerY (p, y)) :=
      (by fun_prop : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2 / Real.sqrt (1 - p.2 ^ 2)))).mul
        hinnerY_meas.lintegral_prod_right'
    have hinnerY_eq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ r : ℝ,
        (∫⁻ y in Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)),
          ENNReal.ofReal (1 / (c - η₀ * x - r * σ₀ * y))) =
        ∫⁻ y : ℝ, innerY ((x, r), y) := by
      intro x hx r
      have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
      refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2))
      · have hsq : x ^ 2 + y ^ 2 < 1 := by
          have habs : |y| < Real.sqrt (1 - x ^ 2) := abs_lt.mpr hy
          have hy2 : y ^ 2 < Real.sqrt (1 - x ^ 2) ^ 2 := by
            rw [← sq_abs y]; exact sq_lt_sq' (by linarith [abs_nonneg y, habs]) habs
          rw [Real.sq_sqrt hx1.le] at hy2; linarith
        rw [Set.indicator_of_mem hy]
        simp [innerY, hsq]
      · have hnsq : ¬ (x ^ 2 + y ^ 2 < 1) := by
          intro hlt
          apply hy
          have hy2 : y ^ 2 < Real.sqrt (1 - x ^ 2) ^ 2 := by
            rw [Real.sq_sqrt hx1.le]; linarith
          have habs : |y| < Real.sqrt (1 - x ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg y) (by simpa [Real.sq_sqrt hx1.le] using hy2)
          exact abs_lt.mp habs
        rw [Set.indicator_of_notMem hy]
        simp [innerY, hnsq]
    have hr_disk_eq : ∀ r : ℝ,
        (∫⁻ x in Set.Ioo (-1 : ℝ) 1, ∫⁻ y : ℝ, innerY ((x, r), y)) =
          ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - η₀ * z.re - r * σ₀ * z.im)) := by
      intro r
      have hx_ind : ∀ x : ℝ, (Set.Ioo (-1 : ℝ) 1).indicator (fun x => ∫⁻ y : ℝ, innerY ((x, r), y)) x =
          ∫⁻ y : ℝ, innerY ((x, r), y) := by
        intro x
        by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hzero : ∀ y : ℝ, innerY ((x, r), y) = 0 := fun y => by
            have hx2 : 1 ≤ x ^ 2 := by
              rcases not_and_or.mp hx with h | h
              · have : x ≤ -1 := not_lt.mp h; nlinarith
              · have : 1 ≤ x := not_lt.mp h; nlinarith
            have hnsq : ¬ (x ^ 2 + y ^ 2 < 1) := by nlinarith [sq_nonneg y]
            simp [innerY, hnsq]
          simp [hzero]
      have hl1 : (∫⁻ x in Set.Ioo (-1 : ℝ) 1, ∫⁻ y : ℝ, innerY ((x, r), y)) =
          ∫⁻ p : ℝ × ℝ, innerY ((p.1, r), p.2) := by
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
        simp_rw [hx_ind]
        have hm_r : Measurable (fun p : ℝ × ℝ => innerY ((p.1, r), p.2)) :=
          hinnerY_meas.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).measurable
        rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hm_r.aemeasurable]
      rw [hl1]
      have mp := Complex.volume_preserving_equiv_real_prod
      have hpre : Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} =
          Metric.ball (0 : ℂ) 1 := by
        ext z
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right,
          Complex.measurableEquivRealProd]
        rw [← sq_lt_sq₀ (norm_nonneg z) (by positivity), Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      have hball_eq : ∫⁻ p : ℝ × ℝ, innerY ((p.1, r), p.2) =
          ∫⁻ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1},
            ENNReal.ofReal (1 / (c - η₀ * p.1 - r * σ₀ * p.2)) := by
        have hm_ball : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} :=
          (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
        rw [← MeasureTheory.lintegral_indicator hm_ball]
        refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [Set.indicator_apply]
        simp only [innerY, Set.mem_setOf_eq]
      rw [hball_eq, ← hpre]
      exact (mp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (c - η₀ * p.1 - r * σ₀ * p.2)))
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}).symm
    rw [hK_total]
    have hK_rew : ∫⁻ x in Set.Ioo (-1 : ℝ) 1, ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) *
            ∫⁻ y in Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)),
              ENNReal.ofReal (1 / (c - η₀ * x - r * σ₀ * y)) =
        ∫⁻ x in Set.Ioo (-1 : ℝ) 1, ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) * ∫⁻ y : ℝ, innerY ((x, r), y) := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      rw [hinnerY_eq x hx r]
    have hswap_xr : ∫⁻ x in Set.Ioo (-1 : ℝ) 1, ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) * ∫⁻ y : ℝ, innerY ((x, r), y) =
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ∫⁻ x in Set.Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (r ^ 2 / Real.sqrt (1 - r ^ 2)) * ∫⁻ y : ℝ, innerY ((x, r), y) :=
      MeasureTheory.lintegral_lintegral_swap (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
        (ν := volume.restrict (Set.Ioo (0 : ℝ) 1)) hG_xr_meas.aemeasurable
    rw [hK_rew, hswap_xr]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    have hm_xr : Measurable (fun x : ℝ => ∫⁻ y : ℝ, innerY ((x, r), y)) :=
      (hinnerY_meas.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).measurable).lintegral_prod_right'
    rw [MeasureTheory.lintegral_const_mul _ hm_xr, hr_disk_eq r]
  exact hK_body

private lemma K_eta_ge_K_zero {c η σ : ℝ} (hc : 1 < c) (hσ : 0 < σ) (hunit : η ^ 2 + σ ^ 2 = 1) :
    ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin v ^ 2 / (c + Real.sqrt (c ^ 2 - Real.sin v ^ 2))) ≤
      ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin v ^ 2 / ((c - η * Real.cos v) +
          Real.sqrt ((c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2))) := by
  have hk_1 := K_eq_disk hc one_pos (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 = 1)
  have hk_2 := K_eq_disk hc hσ hunit
  have hk_0_simp : ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin v ^ 2 / ((c - 0 * Real.cos v) +
          Real.sqrt ((c - 0 * Real.cos v) ^ 2 - 1 ^ 2 * Real.sin v ^ 2))) =
      ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin v ^ 2 / (c + Real.sqrt (c ^ 2 - Real.sin v ^ 2))) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    simp only [zero_mul, sub_zero, one_pow, one_mul]
  rw [hk_0_simp] at hk_1
  set K0 := ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi,
    ENNReal.ofReal (Real.sin v ^ 2 / (c + Real.sqrt (c ^ 2 - Real.sin v ^ 2)))
  set K1 := ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi,
    ENNReal.ofReal (Real.sin v ^ 2 / ((c - η * Real.cos v) +
      Real.sqrt ((c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2)))
  have hle : ENNReal.ofReal Real.pi * K0 ≤ ENNReal.ofReal Real.pi * K1 := by
    rw [hk_1, hk_2]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - 0 * z.re - r * 1 * z.im))
        = ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - r * z.im)) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_ball fun z _ => ?_
          rw [show c - 0 * z.re - r * 1 * z.im = c - r * z.im by ring]
      _ ≤ ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 / (c - η * z.re - r * σ * z.im)) :=
          disk_rot_symm hc hσ hunit hr.1 hr.2
  have hpi_ne0 : ENNReal.ofReal Real.pi ≠ 0 := ENNReal.ofReal_pos.mpr Real.pi_pos |>.ne'
  have hpi_top : ENNReal.ofReal Real.pi ≠ ⊤ := ENNReal.ofReal_lt_top.ne
  calc K0 = (ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal Real.pi * K0) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpi_ne0 hpi_top, one_mul]
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal Real.pi * K1) := by gcongr
    _ = K1 := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpi_ne0 hpi_top, one_mul]

private lemma gEll_nonneg {s u v : ℝ} (hs : 0 < s) (hc : 1 < Real.cosh u) : 0 ≤ gEll s u v := by
  unfold gEll
  set A₁ : ℝ := ((1 + s) * Real.cosh u + (s - 1) * Real.cos v) / 2
  set R₁ : ℝ := ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) + (s : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖
  have hsq : A₁ ^ 2 - R₁ ^ 2 = s * Real.sin v ^ 2 := by
    dsimp [A₁, R₁]; exact elliptic_sq_diff s u v
  have hpos_d : 0 < A₁ := by
    have hlo : -1 ≤ Real.cos v := Real.neg_one_le_cos v
    have hhi : Real.cos v ≤ 1 := Real.cos_le_one v
    have hcosh : (1 + s) * 1 < (1 + s) * Real.cosh u := mul_lt_mul_of_pos_left hc (by linarith)
    dsimp [A₁]
    rcases le_total s 1 with hs1 | hs1
    · have hm : (s - 1) * 1 ≤ (s - 1) * Real.cos v := mul_le_mul_of_nonpos_left hhi (sub_nonpos.mpr hs1)
      linarith
    · have hm : (s - 1) * (-1) ≤ (s - 1) * Real.cos v := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hs1)
      linarith
  have hR₁_nn : 0 ≤ R₁ := norm_nonneg _
  have hts : 0 ≤ s * Real.sin v ^ 2 := mul_nonneg hs.le (sq_nonneg _)
  have hmul_nn : 0 ≤ (A₁ - R₁) * (A₁ + R₁) := by linarith
  exact nonneg_of_mul_nonneg_left hmul_nn (by linarith)

private lemma E2_symm_weight {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (2 * t / (1 + t)) * E2 1 0 1 ≤ E2 t 0 1 := by
  let η : ℝ := (t - 1) / (t + 1)
  let σ : ℝ := 2 * Real.sqrt t / (t + 1)
  have h1t : 0 < 1 + t := by linarith
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hunit : η ^ 2 + σ ^ 2 = 1 := by
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    dsimp [η, σ]
    field_simp [h1t.ne']
    nlinarith [hst]
  have h_u_bd : ∀ u : ℝ, 0 < u →
      ENNReal.ofReal (2 * t / (1 + t)) *
          ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll 1 u v) ≤
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) := by
    intro u hu
    let c : ℝ := Real.cosh u
    have hc : 1 < c := by
      have h1 := Real.one_le_cosh u
      have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
      dsimp [c]; nlinarith [Real.cosh_sq_sub_sinh_sq u, hsh]
    have hhalf_g : ∀ s : ℝ, 0 < s → ∀ f : ℝ → ℝ,
        (∀ v : ℝ, gEll s u v = f v) →
        (∀ v : ℝ, gEll s u (2 * Real.pi - v) = gEll s u v) →
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll s u v) =
          2 * ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll s u v) := by
      intro s hs _ _ heven
      have hcont : Continuous (fun v => gEll s u v) := by
        unfold gEll Phi; fun_prop
      have hint_2pi : IntegrableOn (fun v => gEll s u v) (Set.Ioo 0 (2 * Real.pi)) volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hnn_2pi : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))] fun v => gEll s u v :=
        Filter.Eventually.of_forall fun v => gEll_nonneg hs hc
      have hint_pi : IntegrableOn (fun v => gEll s u v) (Set.Ioo 0 Real.pi) volume :=
        hint_2pi.mono_set (Set.Ioo_subset_Ioo_right (by linarith [Real.pi_pos]))
      have hnn_pi : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] fun v => gEll s u v :=
        Filter.Eventually.of_forall fun v => gEll_nonneg hs hc
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
        (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
      have hcomp := intervalIntegral.integral_comp_sub_left (fun v => gEll s u v) (2 * Real.pi)
        (a := (0 : ℝ)) (b := Real.pi)
      simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
      have h2nd : ∫ v in Real.pi..(2 * Real.pi), gEll s u v = ∫ v in (0 : ℝ)..Real.pi, gEll s u v := by
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun v _ => heven v
      have hreal_2 : ∫ v in Set.Ioo (0 : ℝ) (2 * Real.pi), gEll s u v =
          2 * ∫ v in Set.Ioo (0 : ℝ) Real.pi, gEll s u v := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by positivity),
          ← hsp, h2nd, ← two_mul,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_2pi hnn_2pi, hreal_2,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_pi hnn_pi,
        show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
    have heven_all : ∀ s v : ℝ, gEll s u (2 * Real.pi - v) = gEll s u v := by
      intro s v
      unfold gEll
      have hcos : Real.cos (2 * Real.pi - v) = Real.cos v := by
        rw [Real.cos_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
      have hsin : Real.sin (2 * Real.pi - v) = -Real.sin v := by
        rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
      have hsq1 := elliptic_sq_diff s u (2 * Real.pi - v)
      have hsq2 := elliptic_sq_diff s u v
      rw [hcos, hsin, neg_sq] at hsq1
      set R₁ := ‖(Phi ((u : ℂ) + ((2 * Real.pi - v : ℝ) : ℂ) * Complex.I) - 1) +
            (s : ℂ) * Phi ((u : ℂ) + ((2 * Real.pi - v : ℝ) : ℂ) * Complex.I)‖
      set R₂ := ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) + (s : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖
      dsimp only at hsq1 hsq2
      have hR1 : 0 ≤ R₁ := norm_nonneg _
      have hR2 : 0 ≤ R₂ := norm_nonneg _
      have hnr : R₁ = R₂ := by nlinarith
      rw [hcos, hnr]
    have hg1_pt : ∀ v : ℝ, gEll 1 u v =
        Real.sin v ^ 2 / (c + Real.sqrt (c ^ 2 - Real.sin v ^ 2)) := by
      intro v
      unfold gEll
      have hsq := elliptic_sq_diff 1 u v
      have hcs : ((1 + 1) * Real.cosh u + (1 - 1) * Real.cos v) / 2 = c := by dsimp [c]; ring
      rw [hcs] at hsq
      set R := ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) + (1 : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖
      have hR_sq : R ^ 2 = c ^ 2 - Real.sin v ^ 2 := by
        dsimp only at hsq
        change c ^ 2 - R ^ 2 = 1 * Real.sin v ^ 2 at hsq
        linarith
      have hR_nn : 0 ≤ R := norm_nonneg _
      have hR_eq : R = Real.sqrt (c ^ 2 - Real.sin v ^ 2) := by rw [← Real.sqrt_sq hR_nn, hR_sq]
      have hden : c + R ≠ 0 := by linarith
      rw [show ((1 + 1) * Real.cosh u + (1 - 1) * Real.cos v) / 2 = c from hcs, ← hR_eq]
      change c - R = Real.sin v ^ 2 / (c + R)
      field_simp [hden]
      linarith [hR_sq]
    have hgt_pt : ∀ v : ℝ, ((1 + t) / (2 * t)) * gEll t u (Real.pi - v) =
        Real.sin v ^ 2 / ((c - η * Real.cos v) +
          Real.sqrt ((c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2)) := by
      intro v
      have hcos_p : Real.cos (Real.pi - v) = -Real.cos v := Real.cos_pi_sub v
      have hsin_p : Real.sin (Real.pi - v) = Real.sin v := Real.sin_pi_sub v
      unfold gEll
      have hsq := elliptic_sq_diff t u (Real.pi - v)
      rw [hcos_p, hsin_p] at hsq
      set A₀ : ℝ := ((1 + t) * c + (t - 1) * (-Real.cos v)) / 2
      set R₀ : ℝ := ‖(Phi ((u : ℂ) + ((Real.pi - v : ℝ) : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + ((Real.pi - v : ℝ) : ℂ) * Complex.I)‖
      have hsq_flat : A₀ ^ 2 - R₀ ^ 2 = t * Real.sin v ^ 2 := by
        dsimp [A₀, R₀, c]; dsimp only at hsq; exact hsq
      have hA₀_eq : A₀ = ((1 + t) / 2) * (c - η * Real.cos v) := by
        dsimp [A₀, η]; field_simp [h1t.ne']; ring
      have hη_sq : η ^ 2 < 1 := by linarith only [hunit, sq_pos_of_pos hσ_pos]
      have hη_abs : |η| < 1 := abs_lt.mpr ⟨by nlinarith only [hη_sq], by nlinarith only [hη_sq]⟩
      have hηcos_lt : η * Real.cos v < c := by
        have h1 : |η * Real.cos v| ≤ |η| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one v)
        linarith [(abs_le.mp h1).2, hη_abs, hc]
      have hA₀_pos : 0 < A₀ := by
        rw [hA₀_eq]; exact mul_pos (by positivity) (sub_pos.mpr hηcos_lt)
      have hR₀_nn : 0 ≤ R₀ := norm_nonneg _
      have hR₀_eq : R₀ = ((1 + t) / 2) * Real.sqrt ((c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2) := by
        have hsq' : R₀ ^ 2 = ((1 + t) / 2) ^ 2 * ((c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2) := by
          have hts : σ ^ 2 * ((1 + t) / 2) ^ 2 = t := by
            have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
            dsimp [σ]; field_simp [h1t.ne']; nlinarith [hst]
          calc R₀ ^ 2 = A₀ ^ 2 - t * Real.sin v ^ 2 := by linarith [hsq_flat]
            _ = ((1 + t) / 2) ^ 2 * (c - η * Real.cos v) ^ 2 -
                  (σ ^ 2 * ((1 + t) / 2) ^ 2) * Real.sin v ^ 2 := by rw [hA₀_eq, hts]; ring
            _ = ((1 + t) / 2) ^ 2 * ((c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2) := by ring
        have hpos_r : 0 ≤ (c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2 := by
          have : 0 ≤ R₀ ^ 2 := sq_nonneg _
          nlinarith [sq_pos_of_pos (by positivity : 0 < (1 + t) / 2)]
        have hRHS_nn : 0 ≤ ((1 + t) / 2) * Real.sqrt ((c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2) := by
          positivity
        have hRHS_sq : (((1 + t) / 2) * Real.sqrt ((c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2)) ^ 2 = R₀ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hpos_r, hsq']
        nlinarith
      have hden0 : A₀ + R₀ ≠ 0 := by linarith
      have hdiff0 : ((1 + t) * c + (t - 1) * (-Real.cos v)) / 2 - R₀ = t * Real.sin v ^ 2 / (A₀ + R₀) := by
        change A₀ - R₀ = t * Real.sin v ^ 2 / (A₀ + R₀)
        field_simp [hden0]
        linarith [hsq_flat]
      rw [hcos_p,
        show ((1 + t) * Real.cosh u + (t - 1) * (-Real.cos v)) / 2 = ((1 + t) * c + (t - 1) * (-Real.cos v)) / 2 from rfl,
        hdiff0, hA₀_eq, hR₀_eq]
      have hd_pos : 0 < (c - η * Real.cos v) + Real.sqrt ((c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2) :=
        add_pos_of_pos_of_nonneg (sub_pos.mpr hηcos_lt) (Real.sqrt_nonneg _)
      field_simp [h1t.ne', ht.ne', hd_pos.ne']
    have heq_1 := hhalf_g 1 one_pos _ (fun _ => rfl) (heven_all 1)
    have heq_t := hhalf_g t ht _ (fun _ => rfl) (heven_all t)
    have hflip : ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll t u v) =
        ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll t u (Real.pi - v)) := by
      have hcont : Continuous (fun v => gEll t u v) := by unfold gEll Phi; fun_prop
      have hint1 : IntegrableOn (fun v => gEll t u v) (Set.Ioo 0 Real.pi) volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hint2 : IntegrableOn (fun v => gEll t u (Real.pi - v)) (Set.Ioo 0 Real.pi) volume :=
        (hcont.comp (continuous_const.sub continuous_id)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hnn1 : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] fun v => gEll t u v :=
        Filter.Eventually.of_forall fun v => gEll_nonneg ht hc
      have hnn2 : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] fun v => gEll t u (Real.pi - v) :=
        Filter.Eventually.of_forall fun v => gEll_nonneg ht hc
      have hc_int : ∫ v in (0 : ℝ)..Real.pi, gEll t u v = ∫ v in (0 : ℝ)..Real.pi, gEll t u (Real.pi - v) := by
        have := intervalIntegral.integral_comp_sub_left (fun v => gEll t u v) Real.pi (a := (0 : ℝ)) (b := Real.pi)
        simpa [sub_zero, sub_self] using this.symm
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint1 hnn1,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint2 hnn2,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le Real.pi_pos.le,
        ← intervalIntegral.integral_of_le Real.pi_pos.le, hc_int]
    have hK_bd := K_eta_ge_K_zero hc hσ_pos hunit
    have hK_rew1 : ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll 1 u v) =
        ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin v ^ 2 / (c + Real.sqrt (c ^ 2 - Real.sin v ^ 2))) :=
      MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun v _ => by rw [hg1_pt v]
    have hK_rew2 : ENNReal.ofReal ((1 + t) / (2 * t)) *
          ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll t u (Real.pi - v)) =
        ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin v ^ 2 / ((c - η * Real.cos v) +
            Real.sqrt ((c - η * Real.cos v) ^ 2 - σ ^ 2 * Real.sin v ^ 2))) := by
      rw [← MeasureTheory.lintegral_const_mul _ (by unfold gEll Phi; fun_prop)]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
      rw [← ENNReal.ofReal_mul (by positivity), hgt_pt v]
    rw [heq_1, heq_t, hflip]
    have h_step : ENNReal.ofReal ((1 + t) / (2 * t)) *
          (ENNReal.ofReal (2 * t / (1 + t)) *
            (2 * ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll 1 u v))) =
        2 * ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll 1 u v) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show ((1 + t) / (2 * t)) * (2 * t / (1 + t)) = 1 by field_simp [h1t.ne', ht.ne'],
        ENNReal.ofReal_one, one_mul]
    have h_mul : 2 * ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll 1 u v) ≤
        ENNReal.ofReal ((1 + t) / (2 * t)) *
          (2 * ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll t u (Real.pi - v))) := by
      rw [mul_left_comm (ENNReal.ofReal ((1 + t) / (2 * t))) (2 : ENNReal)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hK_rew1, hK_rew2]
      exact hK_bd
    have hc1 : ENNReal.ofReal ((1 + t) / (2 * t)) ≠ 0 := ENNReal.ofReal_pos.mpr (by positivity) |>.ne'
    have hc2 : ENNReal.ofReal ((1 + t) / (2 * t)) ≠ ⊤ := ENNReal.ofReal_lt_top.ne
    set C1 := ENNReal.ofReal (2 * t / (1 + t))
    set C2 := ENNReal.ofReal ((1 + t) / (2 * t))
    set I1 := ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll 1 u v)
    set I2 := ∫⁻ v in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (gEll t u (Real.pi - v))
    calc C1 * (2 * I1)
        = C2⁻¹ * (C2 * (C1 * (2 * I1))) := by
          rw [← mul_assoc C2⁻¹ C2, ENNReal.inv_mul_cancel hc1 hc2, one_mul]
      _ = C2⁻¹ * (2 * I1) := by rw [h_step]
      _ ≤ C2⁻¹ * (C2 * (2 * I2)) := mul_le_mul_of_nonneg_left h_mul (by positivity)
      _ = 2 * I2 := by
          rw [← mul_assoc C2⁻¹ C2, ENNReal.inv_mul_cancel hc1 hc2, one_mul]
  rw [E2_eq_elliptic (by norm_num : (0 : ℝ) ≤ 1), E2_eq_elliptic ht.le]
  calc ENNReal.ofReal (2 * t / (1 + t)) *
        ((ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll 1 u v))
      = (ENNReal.ofReal Real.pi)⁻¹ *
          (ENNReal.ofReal (2 * t / (1 + t)) *
            ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll 1 u v)) := by ring
    _ = (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * t / (1 + t)) *
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll 1 u v) := by
        congr 1
        symm
        refine MeasureTheory.lintegral_const_mul _ ?_
        have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (gEll 1 p.1 p.2)) := by
          unfold gEll Phi; fun_prop
        exact hm.lintegral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) := by
        refine mul_le_mul_of_nonneg_left (MeasureTheory.lintegral_mono_ae ?_) (by positivity)
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall h_u_bd

end Lemma7_1

section Lemma7_2_And_7_3

private noncomputable def fWeighted {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ j : Fin m, w j * ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, (w j : ℂ) * (1 / (z - ξ j))‖

private lemma fWeighted_nonneg {m : ℕ} (ξ : Fin m → ℂ) {w : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) (z : ℂ) : 0 ≤ fWeighted ξ w z := by
  unfold fWeighted
  have h1 := norm_sum_le (Finset.univ : Finset (Fin m)) (fun j => (w j : ℂ) * (1 / (z - ξ j)))
  have h2 : ∑ j : Fin m, ‖(w j : ℂ) * (1 / (z - ξ j))‖ = ∑ j : Fin m, w j * ‖1 / (z - ξ j)‖ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]
  linarith

private lemma measurable_fWeighted {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) :
    Measurable (fun z : ℂ => fWeighted ξ w z) := by
  unfold fWeighted; fun_prop

private noncomputable def EWeighted {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (fWeighted ξ w z)

private lemma EWeighted_concave {m : ℕ} (ξ : Fin m → ℂ) {w₁ w₂ : Fin m → ℝ}
    (hw₁ : ∀ j, 0 ≤ w₁ j) (hw₂ : ∀ j, 0 ≤ w₂ j) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ENNReal.ofReal θ * EWeighted ξ w₁ + ENNReal.ofReal (1 - θ) * EWeighted ξ w₂ ≤
      EWeighted ξ (fun j => θ * w₁ j + (1 - θ) * w₂ j) := by
  have hw' : ∀ j, 0 ≤ θ * w₁ j + (1 - θ) * w₂ j := fun j =>
    add_nonneg (mul_nonneg hθ0 (hw₁ j)) (mul_nonneg (by linarith) (hw₂ j))
  have hpt : ∀ z : ℂ,
      ENNReal.ofReal θ * ENNReal.ofReal (fWeighted ξ w₁ z) +
        ENNReal.ofReal (1 - θ) * ENNReal.ofReal (fWeighted ξ w₂ z) ≤
      ENNReal.ofReal (fWeighted ξ (fun j => θ * w₁ j + (1 - θ) * w₂ j) z) := by
    intro z
    rw [← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg hθ0 (fWeighted_nonneg ξ hw₁ z))
        (mul_nonneg (by linarith) (fWeighted_nonneg ξ hw₂ z))]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold fWeighted
    have hsum1 : ∑ j : Fin m, (θ * w₁ j + (1 - θ) * w₂ j) * ‖1 / (z - ξ j)‖ =
        θ * ∑ j : Fin m, w₁ j * ‖1 / (z - ξ j)‖ +
          (1 - θ) * ∑ j : Fin m, w₂ j * ‖1 / (z - ξ j)‖ := by
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum2 : ∑ j : Fin m, ((θ * w₁ j + (1 - θ) * w₂ j : ℝ) : ℂ) * (1 / (z - ξ j)) =
        (θ : ℂ) * ∑ j : Fin m, (w₁ j : ℂ) * (1 / (z - ξ j)) +
          ((1 - θ : ℝ) : ℂ) * ∑ j : Fin m, (w₂ j : ℂ) * (1 / (z - ξ j)) := by
      simp_rw [Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have htri : ‖(θ : ℂ) * ∑ j : Fin m, (w₁ j : ℂ) * (1 / (z - ξ j)) +
          ((1 - θ : ℝ) : ℂ) * ∑ j : Fin m, (w₂ j : ℂ) * (1 / (z - ξ j))‖ ≤
        θ * ‖∑ j : Fin m, (w₁ j : ℂ) * (1 / (z - ξ j))‖ +
          (1 - θ) * ‖∑ j : Fin m, (w₂ j : ℂ) * (1 / (z - ξ j))‖ := by
      calc _ ≤ ‖(θ : ℂ) * ∑ j : Fin m, (w₁ j : ℂ) * (1 / (z - ξ j))‖ +
              ‖((1 - θ : ℝ) : ℂ) * ∑ j : Fin m, (w₂ j : ℂ) * (1 / (z - ξ j))‖ := norm_add_le _ _
        _ = _ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ0,
              Real.norm_of_nonneg (show 0 ≤ 1 - θ by linarith)]
    rw [hsum1, hsum2]
    linarith
  have hmono : (∫⁻ z : ℂ, ENNReal.ofReal θ * ENNReal.ofReal (fWeighted ξ w₁ z) +
        ENNReal.ofReal (1 - θ) * ENNReal.ofReal (fWeighted ξ w₂ z)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (fWeighted ξ (fun j => θ * w₁ j + (1 - θ) * w₂ j) z) :=
    MeasureTheory.lintegral_mono hpt
  rw [MeasureTheory.lintegral_add_left ((measurable_fWeighted ξ w₁).ennreal_ofReal.const_mul _),
    MeasureTheory.lintegral_const_mul _ (measurable_fWeighted ξ w₁).ennreal_ofReal,
    MeasureTheory.lintegral_const_mul _ (measurable_fWeighted ξ w₂).ennreal_ofReal] at hmono
  unfold EWeighted
  calc ENNReal.ofReal θ * ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z, ENNReal.ofReal (fWeighted ξ w₁ z)) +
        ENNReal.ofReal (1 - θ) * ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z, ENNReal.ofReal (fWeighted ξ w₂ z))
      = (ENNReal.ofReal Real.pi)⁻¹ *
          (ENNReal.ofReal θ * (∫⁻ z, ENNReal.ofReal (fWeighted ξ w₁ z)) +
            ENNReal.ofReal (1 - θ) * (∫⁻ z, ENNReal.ofReal (fWeighted ξ w₂ z))) := by ring
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ z, ENNReal.ofReal (fWeighted ξ (fun j => θ * w₁ j + (1 - θ) * w₂ j) z) := by
        gcongr

private lemma EWeighted_drop_point {m : ℕ} (ξ : Fin m → ℂ) {w : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) (i₀ : Fin m) :
    EWeighted ξ (fun j => if j = i₀ then 0 else w j) ≤ EWeighted ξ w := by
  unfold EWeighted
  gcongr with z
  unfold fWeighted
  let w' : Fin m → ℝ := fun j => if j = i₀ then 0 else w j
  have hs1 : ∑ j : Fin m, w j * ‖1 / (z - ξ j)‖ =
      w i₀ * ‖1 / (z - ξ i₀)‖ + ∑ j : Fin m, w' j * ‖1 / (z - ξ j)‖ := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => w j * ‖1 / (z - ξ j)‖) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun j => w' j * ‖1 / (z - ξ j)‖) (Finset.mem_univ i₀)]
    simp only [w', ite_true, zero_mul, zero_add, add_right_inj]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  have hs2 : ∑ j : Fin m, (w j : ℂ) * (1 / (z - ξ j)) =
      (w i₀ : ℂ) * (1 / (z - ξ i₀)) + ∑ j : Fin m, (w' j : ℂ) * (1 / (z - ξ j)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => (w j : ℂ) * (1 / (z - ξ j))) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun j => (w' j : ℂ) * (1 / (z - ξ j))) (Finset.mem_univ i₀)]
    simp only [w', ite_true, Complex.ofReal_zero, zero_mul, zero_add, add_right_inj]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  have htri : ‖(w i₀ : ℂ) * (1 / (z - ξ i₀)) + ∑ j : Fin m, (w' j : ℂ) * (1 / (z - ξ j))‖ ≤
      w i₀ * ‖1 / (z - ξ i₀)‖ + ‖∑ j : Fin m, (w' j : ℂ) * (1 / (z - ξ j))‖ := by
    calc _ ≤ ‖(w i₀ : ℂ) * (1 / (z - ξ i₀))‖ + ‖∑ j : Fin m, (w' j : ℂ) * (1 / (z - ξ j))‖ :=
          norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i₀)]
  rw [hs1, hs2]
  linarith

private lemma two_mul_add_cube_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    27 * (x ^ 2 * y) ≤ (2 * x + y) ^ 3 := by
  have h : (2 * x + y) ^ 3 - 27 * (x ^ 2 * y) = (x - y) ^ 2 * (8 * x + y) := by ring
  have hnn : 0 ≤ (x - y) ^ 2 * (8 * x + y) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

private lemma three_mass_hs_sq_lower {S : ℝ} (hS : 0 < S)
    (p q u : ℂ) (ap aq au tp tq tu : ℝ)
    (hap : 0 < ap) (haq : 0 < aq) (hau : 0 < au)
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0)
    (heq : (au : ℂ) * u + (ap : ℂ) * p + (aq : ℂ) * q = 0)
    (htu : tu = 1 - 2 * (au * ‖u‖) / S)
    (htp : tp = 1 - 2 * (ap * ‖p‖) / S)
    (htq : tq = 1 - 2 * (aq * ‖q‖) / S)
    (htsum : tu + tp + tq = 1) (htp0 : 0 ≤ tp) (htq0 : 0 ≤ tq) (htu_pos : 0 < tu) :
    tu / ((1 - tp) * (1 - tq)) ≤ (‖p - q‖ / (‖p‖ + ‖q‖)) ^ 2 ∧
      0 < ‖p - q‖ / (‖p‖ + ‖q‖) := by
  have h1p : 1 - tp = 2 * (ap * ‖p‖) / S := by linarith
  have h1q : 1 - tq = 2 * (aq * ‖q‖) / S := by linarith
  have h1p_pos : 0 < 1 - tp := by rw [h1p]; exact div_pos (mul_pos (by norm_num) (mul_pos hap (norm_pos_iff.mpr hp))) hS
  have h1q_pos : 0 < 1 - tq := by rw [h1q]; exact div_pos (mul_pos (by norm_num) (mul_pos haq (norm_pos_iff.mpr hq))) hS
  have hdot : ‖(ap : ℂ) * p + (aq : ℂ) * q‖ ^ 2 = (au * ‖u‖) ^ 2 := by
    have hh : (ap : ℂ) * p + (aq : ℂ) * q = -((au : ℂ) * u) := eq_neg_of_add_eq_zero_right (by linear_combination heq)
    rw [hh, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hau.le]
  have hp_sq : ‖p‖ ^ 2 = p.re * p.re + p.im * p.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hq_sq : ‖q‖ ^ 2 = q.re * q.re + q.im * q.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hcos : 2 * (ap * aq) * (p.re * q.re + p.im * q.im) =
      (au * ‖u‖) ^ 2 - (ap * ‖p‖) ^ 2 - (aq * ‖q‖) ^ 2 := by
    have h1 : ‖(ap : ℂ) * p + (aq : ℂ) * q‖ ^ 2 =
        (ap * ‖p‖) ^ 2 + (aq * ‖q‖) ^ 2 + 2 * (ap * aq) * (p.re * q.re + p.im * q.im) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination (ap ^ 2) * hp_sq.symm + (aq ^ 2) * hq_sq.symm
    linarith
  have hpq_diff : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * (p.re * q.re + p.im * q.im) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    linear_combination -hp_sq - hq_sq
  have hid : 2 * (p.re * q.re + p.im * q.im) =
      ((au * ‖u‖) ^ 2 - (ap * ‖p‖) ^ 2 - (aq * ‖q‖) ^ 2) / (ap * aq) := by
    field_simp [hap.ne', haq.ne']; linarith
  have hexp_pq : ‖p - q‖ ^ 2 - (‖p‖ - ‖q‖) ^ 2 =
      ‖p‖ * ‖q‖ * (S ^ 2 * tu / ((ap * ‖p‖) * (aq * ‖q‖))) := by
    have htu_S : (ap * ‖p‖ + aq * ‖q‖) ^ 2 - (au * ‖u‖) ^ 2 = S ^ 2 * tu := by
      have hsum3 : (1 - tu) + (1 - tp) + (1 - tq) = 2 := by linarith
      rw [htu, htp, htq] at hsum3
      field_simp [hS.ne'] at hsum3
      have hS1 : ap * ‖p‖ + aq * ‖q‖ + au * ‖u‖ = S := by linarith
      have hS2 : ap * ‖p‖ + aq * ‖q‖ - au * ‖u‖ = S * tu := by
        rw [htu]; field_simp [hS.ne']; linarith
      calc (ap * ‖p‖ + aq * ‖q‖) ^ 2 - (au * ‖u‖) ^ 2
          = (ap * ‖p‖ + aq * ‖q‖ + au * ‖u‖) * (ap * ‖p‖ + aq * ‖q‖ - au * ‖u‖) := by ring
        _ = S * (S * tu) := by rw [hS1, hS2]
        _ = S ^ 2 * tu := by ring
    have h1 : ‖p - q‖ ^ 2 - (‖p‖ - ‖q‖) ^ 2 = 2 * ‖p‖ * ‖q‖ - 2 * (p.re * q.re + p.im * q.im) := by
      rw [hpq_diff]; ring
    have hnum : 2 * ‖p‖ * ‖q‖ * (ap * aq) - ((au * ‖u‖) ^ 2 - (ap * ‖p‖) ^ 2 - (aq * ‖q‖) ^ 2) =
        S ^ 2 * tu := by linarith [htu_S]
    rw [h1, hid]
    have hp0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    field_simp [hap.ne', haq.ne', hp0, hq0]
    have hnum2 : (2 * ‖p‖ * ‖q‖ * (ap * aq) - ((au * ‖u‖) ^ 2 - (ap * ‖p‖) ^ 2 - (aq * ‖q‖) ^ 2)) *
        (‖p‖ * ‖q‖) = S ^ 2 * tu * (‖p‖ * ‖q‖) := by rw [hnum]
    linarith
  have hratio : ‖p - q‖ ^ 2 - (‖p‖ - ‖q‖) ^ 2 =
      4 * ‖p‖ * ‖q‖ * (tu / ((1 - tp) * (1 - tq))) := by
    rw [hexp_pq, h1p, h1q]
    have hp0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    field_simp [hS.ne', hap.ne', haq.ne', hp0, hq0]
    ring
  have hθ_le : tu / ((1 - tp) * (1 - tq)) ≤ 1 := by
    rw [div_le_one (mul_pos h1p_pos h1q_pos)]
    have htpq_nn : 0 ≤ tp * tq := mul_nonneg htp0 htq0
    linarith
  have hpqn_pos : 0 < ‖p‖ + ‖q‖ := add_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq)
  have hdiff_pos : 0 < ‖p - q‖ := by
    have hpq2_pos : 0 < ‖p - q‖ ^ 2 := by
      have h4 : 0 < 4 * ‖p‖ * ‖q‖ * (tu / ((1 - tp) * (1 - tq))) :=
        mul_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hp)) (norm_pos_iff.mpr hq))
          (div_pos htu_pos (mul_pos h1p_pos h1q_pos))
      nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
    exact norm_pos_iff.mpr fun h => by simp [h] at hpq2_pos
  refine ⟨?_, div_pos hdiff_pos hpqn_pos⟩
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hpqn_pos)]
  set θ₀ : ℝ := tu / ((1 - tp) * (1 - tq))
  have hdiff_nn : 0 ≤ (‖p‖ - ‖q‖) ^ 2 := sq_nonneg _
  have hpq_r : ‖p - q‖ ^ 2 = (‖p‖ - ‖q‖) ^ 2 + 4 * ‖p‖ * ‖q‖ * θ₀ := by linarith [hratio]
  have hsum_sq : (‖p‖ + ‖q‖) ^ 2 = (‖p‖ - ‖q‖) ^ 2 + 4 * ‖p‖ * ‖q‖ := by ring
  have hmul : θ₀ * (‖p‖ - ‖q‖) ^ 2 ≤ 1 * (‖p‖ - ‖q‖) ^ 2 :=
    mul_le_mul_of_nonneg_right hθ_le hdiff_nn
  rw [hpq_r, hsum_sq]
  linarith

set_option maxHeartbeats 800000 in
private lemma three_mass_sin_sum_ge {z₁ z₂ z₃ : ℂ} {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0)
    (hbal : (a₁ : ℂ) * z₁ + (a₂ : ℂ) * z₂ + (a₃ : ℂ) * z₃ = 0) :
    let S : ℝ := a₁ * ‖z₁‖ + a₂ * ‖z₂‖ + a₃ * ‖z₃‖
    let t₁ : ℝ := 1 - 2 * (a₁ * ‖z₁‖) / S
    let t₂ : ℝ := 1 - 2 * (a₂ * ‖z₂‖) / S
    let t₃ : ℝ := 1 - 2 * (a₃ * ‖z₃‖) / S
    0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ t₁ + t₂ + t₃ = 1 ∧
      (Real.sqrt 3 / 2 : ℝ) * S ≤
        (S * t₁) * (‖z₂ - z₃‖ / (‖z₂‖ + ‖z₃‖)) +
        (S * t₂) * (‖z₃ - z₁‖ / (‖z₃‖ + ‖z₁‖)) +
        (S * t₃) * (‖z₁ - z₂‖ / (‖z₁‖ + ‖z₂‖)) := by
  intro S t₁ t₂ t₃
  let r₁ : ℝ := a₁ * ‖z₁‖
  let r₂ : ℝ := a₂ * ‖z₂‖
  let r₃ : ℝ := a₃ * ‖z₃‖
  have hr₁ : 0 < r₁ := mul_pos ha₁ (norm_pos_iff.mpr hz₁)
  have hr₂ : 0 < r₂ := mul_pos ha₂ (norm_pos_iff.mpr hz₂)
  have hr₃ : 0 < r₃ := mul_pos ha₃ (norm_pos_iff.mpr hz₃)
  have hS : 0 < S := by dsimp [S]; linarith
  have htri_r : ∀ p₁ p₂ p₃ : ℂ, p₁ + p₂ + p₃ = 0 → ‖p₁‖ ≤ ‖p₂‖ + ‖p₃‖ := fun p₁ p₂ p₃ hp => by
    have : p₁ = -(p₂ + p₃) := eq_neg_of_add_eq_zero_left (by linear_combination hp)
    rw [this, norm_neg]; exact norm_add_le _ _
  have htri1 : r₁ ≤ r₂ + r₃ := by
    have := htri_r ((a₁ : ℂ) * z₁) ((a₂ : ℂ) * z₂) ((a₃ : ℂ) * z₃) hbal
    simpa [r₁, r₂, r₃, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₁.le,
      Real.norm_of_nonneg ha₂.le, Real.norm_of_nonneg ha₃.le] using this
  have htri2 : r₂ ≤ r₃ + r₁ := by
    have := htri_r ((a₂ : ℂ) * z₂) ((a₃ : ℂ) * z₃) ((a₁ : ℂ) * z₁) (by linear_combination hbal)
    simpa [r₁, r₂, r₃, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₁.le,
      Real.norm_of_nonneg ha₂.le, Real.norm_of_nonneg ha₃.le] using this
  have htri3 : r₃ ≤ r₁ + r₂ := by
    have := htri_r ((a₃ : ℂ) * z₃) ((a₁ : ℂ) * z₁) ((a₂ : ℂ) * z₂) (by linear_combination hbal)
    simpa [r₁, r₂, r₃, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₁.le,
      Real.norm_of_nonneg ha₂.le, Real.norm_of_nonneg ha₃.le] using this
  have ht₁0 : 0 ≤ t₁ := by dsimp [t₁, S]; rw [sub_nonneg, div_le_one hS]; change 2 * r₁ ≤ r₁ + r₂ + r₃; linarith
  have ht₂0 : 0 ≤ t₂ := by dsimp [t₂, S]; rw [sub_nonneg, div_le_one hS]; change 2 * r₂ ≤ r₁ + r₂ + r₃; linarith
  have ht₃0 : 0 ≤ t₃ := by dsimp [t₃, S]; rw [sub_nonneg, div_le_one hS]; change 2 * r₃ ≤ r₁ + r₂ + r₃; linarith
  have ht_sum : t₁ + t₂ + t₃ = 1 := by
    dsimp [t₁, t₂, t₃, S]; field_simp [hS.ne']; ring
  have hs_sq_lower := three_mass_hs_sq_lower hS
  let s₁ : ℝ := ‖z₂ - z₃‖ / (‖z₂‖ + ‖z₃‖)
  let s₂ : ℝ := ‖z₃ - z₁‖ / (‖z₃‖ + ‖z₁‖)
  let s₃ : ℝ := ‖z₁ - z₂‖ / (‖z₁‖ + ‖z₂‖)
  have hs_le1 : ∀ s ∈ ({s₁, s₂, s₃} : Set ℝ), s ≤ 1 := by
    rintro s (rfl | rfl | rfl)
    · rw [div_le_one (add_pos (norm_pos_iff.mpr hz₂) (norm_pos_iff.mpr hz₃))]
      exact norm_sub_le z₂ z₃
    · rw [div_le_one (add_pos (norm_pos_iff.mpr hz₃) (norm_pos_iff.mpr hz₁))]
      exact norm_sub_le z₃ z₁
    · rw [div_le_one (add_pos (norm_pos_iff.mpr hz₁) (norm_pos_iff.mpr hz₂))]
      exact norm_sub_le z₁ z₂
  let A : ℝ := t₁ * s₁ + t₂ * s₂ + t₃ * s₃
  let b₁ : ℝ := if 0 < t₁ then t₁ / s₁ ^ 2 else 0
  let b₂ : ℝ := if 0 < t₂ then t₂ / s₂ ^ 2 else 0
  let b₃ : ℝ := if 0 < t₃ then t₃ / s₃ ^ 2 else 0
  let B : ℝ := b₁ + b₂ + b₃
  have hb₁_bd : 0 ≤ b₁ ∧ b₁ ≤ (1 - t₂) * (1 - t₃) ∧ (0 < t₁ → 0 < b₁) ∧
      (0 < t₁ → t₁ * b₁ = (t₁ / s₁) ^ 2) := by
    dsimp [b₁]
    split_ifs with ht
    · obtain ⟨hlo, hspos⟩ := hs_sq_lower z₂ z₃ z₁ a₂ a₃ a₁ t₂ t₃ t₁ ha₂ ha₃ ha₁ hz₂ hz₃ hz₁
        (by linear_combination hbal) rfl rfl rfl ht_sum ht₂0 ht₃0 ht
      have hs1_le : t₁ / s₁ ^ 2 ≤ (1 - t₂) * (1 - t₃) := by
        have h1p : 0 < 1 - t₂ := by
          have : t₂ + t₃ = 1 - t₁ := by linarith
          have : t₁ < 1 := by
            have : 1 - t₁ = 2 * r₁ / S := by dsimp [t₁, S]; ring
            have : 0 < 2 * r₁ / S := div_pos (by linarith) hS
            linarith
          nlinarith
        have h1q : 0 < 1 - t₃ := by
          have : t₂ ≤ 1 - t₁ := by linarith
          linarith
        rw [div_le_iff₀ (sq_pos_of_pos hspos)]
        have := mul_le_mul_of_nonneg_left hlo (mul_pos h1p h1q).le
        rw [mul_div_cancel₀ _ (mul_pos h1p h1q).ne'] at this
        linarith
      exact ⟨div_nonneg ht.le (sq_nonneg _), hs1_le, fun _ => div_pos ht (sq_pos_of_pos hspos),
        fun _ => by ring⟩
    · have ht0 : t₁ = 0 := le_antisymm (not_lt.mp ht) ht₁0
      have h12 : 0 ≤ 1 - t₂ := by linarith
      have h13 : 0 ≤ 1 - t₃ := by linarith
      exact ⟨le_rfl, mul_nonneg h12 h13, fun h => absurd h ht, fun h => absurd h ht⟩
  have hb₂_bd : 0 ≤ b₂ ∧ b₂ ≤ (1 - t₃) * (1 - t₁) ∧ (0 < t₂ → 0 < b₂) := by
    dsimp [b₂]
    split_ifs with ht
    · obtain ⟨hlo, hspos⟩ := hs_sq_lower z₃ z₁ z₂ a₃ a₁ a₂ t₃ t₁ t₂ ha₃ ha₁ ha₂ hz₃ hz₁ hz₂
        (by linear_combination hbal) rfl rfl rfl (by linarith only [ht_sum]) ht₃0 ht₁0 ht
      have h1p : 0 < 1 - t₃ := by linarith only [ht, ht₁0, ht_sum]
      have h1q : 0 < 1 - t₁ := by linarith only [ht, ht₃0, ht_sum]
      rw [div_le_iff₀ (sq_pos_of_pos hspos)]
      have := mul_le_mul_of_nonneg_left hlo (mul_pos h1p h1q).le
      rw [mul_div_cancel₀ _ (mul_pos h1p h1q).ne'] at this
      exact ⟨div_nonneg ht.le (sq_nonneg _), by linarith only [this], fun _ => div_pos ht (sq_pos_of_pos hspos)⟩
    · exact ⟨le_rfl, mul_nonneg (by linarith only [ht₁0, ht₂0, ht_sum]) (by linarith only [ht₂0, ht₃0, ht_sum]), fun h => absurd h ht⟩
  have hb₃_bd : 0 ≤ b₃ ∧ b₃ ≤ (1 - t₁) * (1 - t₂) ∧ (0 < t₃ → 0 < b₃) := by
    dsimp [b₃]
    split_ifs with ht
    · obtain ⟨hlo, hspos⟩ := hs_sq_lower z₁ z₂ z₃ a₁ a₂ a₃ t₁ t₂ t₃ ha₁ ha₂ ha₃ hz₁ hz₂ hz₃
        (by linear_combination hbal) rfl rfl rfl (by linarith only [ht_sum]) ht₁0 ht₂0 ht
      have h1p : 0 < 1 - t₁ := by
        rw [show (1 : ℝ) - t₁ = t₂ + t₃ by linarith only [ht_sum]]
        exact add_pos_of_nonneg_of_pos ht₂0 ht
      have h1q : 0 < 1 - t₂ := by
        rw [show (1 : ℝ) - t₂ = t₁ + t₃ by linarith only [ht_sum]]
        exact add_pos_of_nonneg_of_pos ht₁0 ht
      rw [div_le_iff₀ (sq_pos_of_pos hspos)]
      have := mul_le_mul_of_nonneg_left hlo (mul_pos h1p h1q).le
      rw [mul_div_cancel₀ _ (mul_pos h1p h1q).ne'] at this
      exact ⟨div_nonneg ht.le (sq_nonneg _), by linarith only [this], fun _ => div_pos ht (sq_pos_of_pos hspos)⟩
    · exact ⟨le_rfl, mul_nonneg (by linarith only [ht₂0, ht₃0, ht_sum]) (by linarith only [ht₁0, ht₃0, ht_sum]), fun h => absurd h ht⟩
  have hB_le : B ≤ 4 / 3 := by
    have hexp : (1 - t₂) * (1 - t₃) + (1 - t₃) * (1 - t₁) + (1 - t₁) * (1 - t₂) =
        1 + (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) := by
      have : (1 - t₂) + (1 - t₃) + (1 - t₁) = 2 := by linarith
      nlinarith
    have hsym : 3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) ≤ (t₁ + t₂ + t₃) ^ 2 := by
      nlinarith [sq_nonneg (t₁ - t₂), sq_nonneg (t₂ - t₃), sq_nonneg (t₃ - t₁)]
    rw [ht_sum] at hsym
    dsimp [B]; linarith [hb₁_bd.2.1, hb₂_bd.2.1, hb₃_bd.2.1]
  have hA_pos : 0 < A := by
    rcases lt_or_eq_of_le ht₁0 with h1 | h1
    · obtain ⟨_, hspos⟩ := hs_sq_lower z₂ z₃ z₁ a₂ a₃ a₁ t₂ t₃ t₁ ha₂ ha₃ ha₁ hz₂ hz₃ hz₁
        (by linear_combination hbal) rfl rfl rfl ht_sum ht₂0 ht₃0 h1
      have : 0 ≤ t₂ * s₂ := mul_nonneg ht₂0 (div_nonneg (norm_nonneg _) (add_pos (norm_pos_iff.mpr hz₃) (norm_pos_iff.mpr hz₁)).le)
      have : 0 ≤ t₃ * s₃ := mul_nonneg ht₃0 (div_nonneg (norm_nonneg _) (add_pos (norm_pos_iff.mpr hz₁) (norm_pos_iff.mpr hz₂)).le)
      dsimp [A]; nlinarith
    · rcases lt_or_eq_of_le ht₂0 with h2 | h2
      · obtain ⟨_, hspos⟩ := hs_sq_lower z₃ z₁ z₂ a₃ a₁ a₂ t₃ t₁ t₂ ha₃ ha₁ ha₂ hz₃ hz₁ hz₂
          (by linear_combination hbal) rfl rfl rfl (by linarith only [ht_sum]) ht₃0 ht₁0 h2
        have : 0 ≤ t₁ * s₁ := by rw [← h1, zero_mul]
        have : 0 ≤ t₃ * s₃ := mul_nonneg ht₃0 (div_nonneg (norm_nonneg _) (add_pos (norm_pos_iff.mpr hz₁) (norm_pos_iff.mpr hz₂)).le)
        dsimp [A]; nlinarith
      · have h3 : 0 < t₃ := by linarith only [ht_sum, h1, h2]
        obtain ⟨_, hspos⟩ := hs_sq_lower z₁ z₂ z₃ a₁ a₂ a₃ t₁ t₂ t₃ ha₁ ha₂ ha₃ hz₁ hz₂ hz₃
          (by linear_combination hbal) rfl rfl rfl (by linarith only [ht_sum]) ht₁0 ht₂0 h3
        have : 0 ≤ t₁ * s₁ := by rw [← h1, zero_mul]
        have : 0 ≤ t₂ * s₂ := by rw [← h2, zero_mul]
        dsimp [A]; nlinarith
  have hB_pos : 0 < B := by
    rcases lt_or_eq_of_le ht₁0 with h1 | h1
    · have := hb₁_bd.2.2.1 h1; dsimp [B]; linarith [hb₂_bd.1, hb₃_bd.1]
    · rcases lt_or_eq_of_le ht₂0 with h2 | h2
      · have := hb₂_bd.2.2 h2; dsimp [B]; linarith [hb₁_bd.1, hb₃_bd.1]
      · have h3 : 0 < t₃ := by linarith only [ht_sum, h1, h2]
        have := hb₃_bd.2.2 h3; dsimp [B]; linarith [hb₁_bd.1, hb₂_bd.1]
  have hA2B : 1 ≤ A ^ 2 * B := by
    by_contra! hlt
    have hterm_ge : ∀ (t s b : ℝ), 0 ≤ t → 0 ≤ b →
        (0 < t → 0 < s ∧ b = t / s ^ 2) →
        3 * t ≤ 2 * (t * s / A) + b / B ∧ (0 < t → 3 * t < 2 * (t * s / A) + b / B) := by
      intro t s b ht0 hb0 hif
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · have : 0 ≤ b / B := div_nonneg hb0 hB_pos.le
        exact ⟨by simp only [zero_mul, zero_div, mul_zero, zero_add]; exact this, fun h => absurd h (lt_irrefl 0)⟩
      · obtain ⟨hspos, rfl⟩ := hif htpos
        have hx : 0 < t * s / A := div_pos (mul_pos htpos hspos) hA_pos
        have hy : 0 < (t / s ^ 2) / B := div_pos (div_pos htpos (sq_pos_of_pos hspos)) hB_pos
        have hcube := two_mul_add_cube_ge hx hy
        have hprod : (t * s / A) ^ 2 * ((t / s ^ 2) / B) = t ^ 3 / (A ^ 2 * B) := by
          field_simp [hA_pos.ne', hB_pos.ne', hspos.ne']
        rw [hprod] at hcube
        have hlt3 : (3 * t) ^ 3 < (2 * (t * s / A) + (t / s ^ 2) / B) ^ 3 := by
          have : 27 * t ^ 3 < 27 * (t ^ 3 / (A ^ 2 * B)) := by
            rw [← mul_div_assoc, lt_div_iff₀ (mul_pos (sq_pos_of_pos hA_pos) hB_pos)]
            have ht3_pos : 0 < t ^ 3 := pow_pos htpos 3
            nlinarith
          nlinarith
        have hstrict : 3 * t < 2 * (t * s / A) + (t / s ^ 2) / B := by
          by_contra! hle
          have hpos_lhs : 0 ≤ 2 * (t * s / A) + (t / s ^ 2) / B := by linarith
          have : (2 * (t * s / A) + (t / s ^ 2) / B) ^ 3 ≤ (3 * t) ^ 3 :=
            pow_le_pow_left₀ hpos_lhs hle 3
          linarith
        exact ⟨hstrict.le, fun _ => hstrict⟩
    obtain ⟨hc1_le, hc1_lt⟩ := hterm_ge t₁ s₁ b₁ ht₁0 hb₁_bd.1 (fun ht => by
      obtain ⟨_, hspos⟩ := hs_sq_lower z₂ z₃ z₁ a₂ a₃ a₁ t₂ t₃ t₁ ha₂ ha₃ ha₁ hz₂ hz₃ hz₁
        (by linear_combination hbal) rfl rfl rfl ht_sum ht₂0 ht₃0 ht
      exact ⟨hspos, if_pos ht⟩)
    obtain ⟨hc2_le, hc2_lt⟩ := hterm_ge t₂ s₂ b₂ ht₂0 hb₂_bd.1 (fun ht => by
      obtain ⟨_, hspos⟩ := hs_sq_lower z₃ z₁ z₂ a₃ a₁ a₂ t₃ t₁ t₂ ha₃ ha₁ ha₂ hz₃ hz₁ hz₂
        (by linear_combination hbal) rfl rfl rfl (by linarith only [ht_sum]) ht₃0 ht₁0 ht
      exact ⟨hspos, if_pos ht⟩)
    obtain ⟨hc3_le, hc3_lt⟩ := hterm_ge t₃ s₃ b₃ ht₃0 hb₃_bd.1 (fun ht => by
      obtain ⟨_, hspos⟩ := hs_sq_lower z₁ z₂ z₃ a₁ a₂ a₃ t₁ t₂ t₃ ha₁ ha₂ ha₃ hz₁ hz₂ hz₃
        (by linear_combination hbal) rfl rfl rfl (by linarith only [ht_sum]) ht₁0 ht₂0 ht
      exact ⟨hspos, if_pos ht⟩)
    have hsum_lt : 3 * (t₁ + t₂ + t₃) <
        2 * (t₁ * s₁ / A + t₂ * s₂ / A + t₃ * s₃ / A) + (b₁ / B + b₂ / B + b₃ / B) := by
      rcases lt_or_eq_of_le ht₁0 with h1 | h1
      · linarith [hc1_lt h1]
      · rcases lt_or_eq_of_le ht₂0 with h2 | h2
        · linarith [hc2_lt h2]
        · have h3 : 0 < t₃ := by linarith only [ht_sum, h1, h2]
          linarith [hc3_lt h3]
    have hA_sum : t₁ * s₁ / A + t₂ * s₂ / A + t₃ * s₃ / A = 1 := by
      rw [← add_div, ← add_div]
      change A / A = 1
      exact div_self hA_pos.ne'
    have hB_sum : b₁ / B + b₂ / B + b₃ / B = 1 := by
      rw [← add_div, ← add_div]
      change B / B = 1
      exact div_self hB_pos.ne'
    rw [ht_sum, hA_sum, hB_sum] at hsum_lt
    linarith
  refine ⟨ht₁0, ht₂0, ht₃0, ht_sum, ?_⟩
  have hA_sq : 3 / 4 ≤ A ^ 2 := by nlinarith
  have hA_ge : Real.sqrt 3 / 2 ≤ A := by
    rw [← Real.sqrt_sq hA_pos.le]
    have : Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [this]
    exact Real.sqrt_le_sqrt hA_sq
  calc (Real.sqrt 3 / 2 : ℝ) * S ≤ A * S := mul_le_mul_of_nonneg_right hA_ge hS.le
    _ = (S * t₁) * s₁ + (S * t₂) * s₂ + (S * t₃) * s₃ := by dsimp [A]; ring



private lemma EWeighted_pair_eq {m : ℕ} (ξ : Fin m → ℂ) {w : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂)
    (hzero : ∀ j, j ≠ i₁ → j ≠ i₂ → w j = 0) (hi₁ : 0 < w i₁) :
    EWeighted ξ w = ENNReal.ofReal (w i₁) * E2 (w i₂ / w i₁) (ξ i₁) (ξ i₂) := by
  have hpt : ∀ z : ℂ, ENNReal.ofReal (fWeighted ξ w z) =
      ENNReal.ofReal (w i₁) * ENNReal.ofReal (f2 (w i₂ / w i₁) (ξ i₁) (ξ i₂) z) := by
    intro z
    have hf : fWeighted ξ w z = w i₁ * f2 (w i₂ / w i₁) (ξ i₁) (ξ i₂) z := by
      unfold fWeighted f2
      have hs1 : ∑ j : Fin m, w j * ‖1 / (z - ξ j)‖ =
          w i₁ * ‖1 / (z - ξ i₁)‖ + w i₂ * ‖1 / (z - ξ i₂)‖ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hi₂m : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
        rw [← Finset.add_sum_erase _ _ hi₂m]
        have hsum0 : ∑ j ∈ (Finset.univ.erase i₁).erase i₂, w j * ‖1 / (z - ξ j)‖ = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have h1 := Finset.mem_erase.mp hj
            have h2 := Finset.mem_erase.mp h1.2
            rw [hzero j h2.1 h1.1, zero_mul]
        rw [hsum0, add_zero]
      have hs2 : ∑ j : Fin m, (w j : ℂ) * (1 / (z - ξ j)) =
          (w i₁ : ℂ) * (1 / (z - ξ i₁)) + (w i₂ : ℂ) * (1 / (z - ξ i₂)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
        have hi₂m : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
        rw [← Finset.add_sum_erase _ _ hi₂m]
        have hsum0 : ∑ j ∈ (Finset.univ.erase i₁).erase i₂, (w j : ℂ) * (1 / (z - ξ j)) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have h1 := Finset.mem_erase.mp hj
            have h2 := Finset.mem_erase.mp h1.2
            rw [hzero j h2.1 h1.1, Complex.ofReal_zero, zero_mul]
        rw [hsum0, add_zero]
      have hfac : (w i₁ : ℂ) * (1 / (z - ξ i₁)) + (w i₂ : ℂ) * (1 / (z - ξ i₂)) =
          (w i₁ : ℂ) * (1 / (z - ξ i₁) + ((w i₂ / w i₁ : ℝ) : ℂ) * (1 / (z - ξ i₂))) := by
        push_cast; field_simp [hi₁.ne']
      have hnorm : ‖(w i₁ : ℂ) * (1 / (z - ξ i₁) + ((w i₂ / w i₁ : ℝ) : ℂ) * (1 / (z - ξ i₂)))‖ =
          w i₁ * ‖1 / (z - ξ i₁) + ((w i₂ / w i₁ : ℝ) : ℂ) * (1 / (z - ξ i₂))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hi₁.le]
      rw [hs1, hs2, hfac, hnorm]
      field_simp [hi₁.ne']
    rw [hf, ENNReal.ofReal_mul hi₁.le]
  unfold EWeighted E2
  simp_rw [hpt]
  rw [MeasureTheory.lintegral_const_mul _ (measurable_f2 _ _ _).ennreal_ofReal]
  ring

private lemma EWeighted_pair_lower {m : ℕ} (ξ : Fin m → ℂ) {w : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂)
    (hzero : ∀ j, j ≠ i₁ → j ≠ i₂ → w j = 0) (hi₁ : 0 < w i₁) (hi₂ : 0 < w i₂) :
    ENNReal.ofReal ((2 * w i₁ * w i₂ / (w i₁ + w i₂)) * ‖ξ i₁ - ξ i₂‖ * (913 / 1000 : ℝ)) ≤
      EWeighted ξ w := by
  have ht : 0 < w i₂ / w i₁ := div_pos hi₂ hi₁
  have h1 := EWeighted_pair_eq ξ hw hne hzero hi₁
  have h2 := E2_scale ht.le (ξ i₁) (ξ i₂)
  rw [norm_sub_rev] at h2
  have h3 := E2_symm_weight ht
  have h4 := E2_one_ge_913
  have hcoef : w i₁ * (2 * (w i₂ / w i₁) / (1 + w i₂ / w i₁)) = 2 * w i₁ * w i₂ / (w i₁ + w i₂) := by
    field_simp [hi₁.ne', (show w i₁ + w i₂ ≠ 0 by linarith)]
  have h2c : 0 ≤ 2 * (w i₂ / w i₁) / (1 + w i₂ / w i₁) := by positivity
  calc ENNReal.ofReal ((2 * w i₁ * w i₂ / (w i₁ + w i₂)) * ‖ξ i₁ - ξ i₂‖ * (913 / 1000 : ℝ))
      = ENNReal.ofReal (w i₁) * ENNReal.ofReal ‖ξ i₁ - ξ i₂‖ *
          (ENNReal.ofReal (2 * (w i₂ / w i₁) / (1 + w i₂ / w i₁)) * ENNReal.ofReal (913 / 1000 : ℝ)) := by
        rw [← ENNReal.ofReal_mul h2c, ← ENNReal.ofReal_mul hi₁.le,
          ← ENNReal.ofReal_mul (mul_nonneg hi₁.le (norm_nonneg _))]
        congr 1; linear_combination (‖ξ i₁ - ξ i₂‖ * (913 / 1000 : ℝ)) * hcoef.symm
    _ ≤ ENNReal.ofReal (w i₁) * ENNReal.ofReal ‖ξ i₁ - ξ i₂‖ *
          (ENNReal.ofReal (2 * (w i₂ / w i₁) / (1 + w i₂ / w i₁)) * E2 1 0 1) := by gcongr
    _ ≤ ENNReal.ofReal (w i₁) * (ENNReal.ofReal ‖ξ i₁ - ξ i₂‖ * E2 (w i₂ / w i₁) 0 1) := by
        rw [mul_assoc (ENNReal.ofReal (w i₁))]
        gcongr
    _ = EWeighted ξ w := by rw [← h2, ← h1]

private lemma EWeighted_three_pair_split {m : ℕ} (ξ : Fin m → ℂ) {w : Fin m → ℝ}
    {i₁ i₂ i₃ : Fin m} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hzero : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → w j = 0)
    (hi₁ : 0 < w i₁) (hi₂ : 0 < w i₂) (hi₃ : 0 < w i₃)
    (hz₁ : ξ i₁ ≠ 0) (hz₂ : ξ i₂ ≠ 0) (hz₃ : ξ i₃ ≠ 0)
    (hbal : ∑ j : Fin m, (w j : ℂ) * ξ j = 0) :
    ENNReal.ofReal ((Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, w j * ‖ξ j‖) ≤
      EWeighted ξ w := by
  have hsum_bal : (w i₁ : ℂ) * ξ i₁ + (w i₂ : ℂ) * ξ i₂ + (w i₃ : ℂ) * ξ i₃ = 0 := by
    rw [← hbal]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    have hi₂m : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩
    rw [← Finset.add_sum_erase _ _ hi₂m]
    have hi₃m : i₃ ∈ (Finset.univ.erase i₁).erase i₂ :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i₃⟩⟩
    rw [← Finset.add_sum_erase _ _ hi₃m]
    have hrest : ∑ j ∈ ((Finset.univ.erase i₁).erase i₂).erase i₃, (w j : ℂ) * ξ j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have ha := Finset.mem_erase.mp hj
        have hb := Finset.mem_erase.mp ha.2
        have hc := Finset.mem_erase.mp hb.2
        rw [hzero j hc.1 hb.1 ha.1, Complex.ofReal_zero, zero_mul]
    rw [hrest, add_zero, add_assoc]
  have hsum_norm : ∑ j : Fin m, w j * ‖ξ j‖ =
      w i₁ * ‖ξ i₁‖ + w i₂ * ‖ξ i₂‖ + w i₃ * ‖ξ i₃‖ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    have hi₂m : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i₂⟩
    rw [← Finset.add_sum_erase _ _ hi₂m]
    have hi₃m : i₃ ∈ (Finset.univ.erase i₁).erase i₂ :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i₃⟩⟩
    rw [← Finset.add_sum_erase _ _ hi₃m]
    have hrest : ∑ j ∈ ((Finset.univ.erase i₁).erase i₂).erase i₃, w j * ‖ξ j‖ = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have ha := Finset.mem_erase.mp hj
        have hb := Finset.mem_erase.mp ha.2
        have hc := Finset.mem_erase.mp hb.2
        rw [hzero j hc.1 hb.1 ha.1, zero_mul]
    rw [hrest, add_zero, add_assoc]
  obtain ⟨ht₁0, ht₂0, ht₃0, ht_sum, hS_ge⟩ :=
    three_mass_sin_sum_ge hi₁ hi₂ hi₃ hz₁ hz₂ hz₃ hsum_bal
  set S : ℝ := w i₁ * ‖ξ i₁‖ + w i₂ * ‖ξ i₂‖ + w i₃ * ‖ξ i₃‖
  set t₁ : ℝ := 1 - 2 * (w i₁ * ‖ξ i₁‖) / S
  set t₂ : ℝ := 1 - 2 * (w i₂ * ‖ξ i₂‖) / S
  set t₃ : ℝ := 1 - 2 * (w i₃ * ‖ξ i₃‖) / S
  have hS_pos : 0 < S := by
    dsimp [S]
    exact add_pos (add_pos (mul_pos hi₁ (norm_pos_iff.mpr hz₁))
      (mul_pos hi₂ (norm_pos_iff.mpr hz₂))) (mul_pos hi₃ (norm_pos_iff.mpr hz₃))
  let pWeight : Fin m → Fin m → ℝ → Fin m → ℝ := fun a b ta j =>
    if j = a then S * ta / (2 * ‖ξ a‖) else if j = b then S * ta / (2 * ‖ξ b‖) else 0
  have hsplit_pt : ∀ z : ℂ,
      ENNReal.ofReal (fWeighted ξ (pWeight i₂ i₃ t₁) z) +
        ENNReal.ofReal (fWeighted ξ (pWeight i₃ i₁ t₂) z) +
        ENNReal.ofReal (fWeighted ξ (pWeight i₁ i₂ t₃) z) ≤
      ENNReal.ofReal (fWeighted ξ w z) := by
    intro z
    have hnn1 := fWeighted_nonneg ξ (w := pWeight i₂ i₃ t₁) (fun j => by
      dsimp [pWeight]; split_ifs <;> positivity) z
    have hnn2 := fWeighted_nonneg ξ (w := pWeight i₃ i₁ t₂) (fun j => by
      dsimp [pWeight]; split_ifs <;> positivity) z
    have hnn3 := fWeighted_nonneg ξ (w := pWeight i₁ i₂ t₃) (fun j => by
      dsimp [pWeight]; split_ifs <;> positivity) z
    rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3]
    apply ENNReal.ofReal_le_ofReal
    have hw_sum : ∀ j : Fin m, pWeight i₂ i₃ t₁ j + pWeight i₃ i₁ t₂ j + pWeight i₁ i₂ t₃ j = w j := by
      intro j
      dsimp [pWeight]
      by_cases hj1 : j = i₁
      · rw [hj1]
        simp only [h12, h13, ite_false, ite_true]
        have heq : 0 + S * t₂ / (2 * ‖ξ i₁‖) + S * t₃ / (2 * ‖ξ i₁‖) =
            S * (1 - t₁) / (2 * ‖ξ i₁‖) := by
          calc 0 + S * t₂ / (2 * ‖ξ i₁‖) + S * t₃ / (2 * ‖ξ i₁‖)
              = S * (t₂ + t₃) / (2 * ‖ξ i₁‖) := by ring
            _ = S * (1 - t₁) / (2 * ‖ξ i₁‖) := by rw [show t₂ + t₃ = 1 - t₁ by linarith]
        rw [heq]
        have h1t : 1 - t₁ = 2 * (w i₁ * ‖ξ i₁‖) / S := by dsimp [t₁]; ring
        rw [h1t]
        have hn1 : ‖ξ i₁‖ ≠ 0 := norm_ne_zero_iff.mpr hz₁
        field_simp [hS_pos.ne', hn1]
      · by_cases hj2 : j = i₂
        · rw [hj2]
          simp only [h12.symm, h23, ite_false, ite_true]
          have heq : S * t₁ / (2 * ‖ξ i₂‖) + 0 + S * t₃ / (2 * ‖ξ i₂‖) =
              S * (1 - t₂) / (2 * ‖ξ i₂‖) := by
            calc S * t₁ / (2 * ‖ξ i₂‖) + 0 + S * t₃ / (2 * ‖ξ i₂‖)
                = S * (t₁ + t₃) / (2 * ‖ξ i₂‖) := by ring
              _ = S * (1 - t₂) / (2 * ‖ξ i₂‖) := by rw [show t₁ + t₃ = 1 - t₂ by linarith]
          rw [heq]
          have h1t : 1 - t₂ = 2 * (w i₂ * ‖ξ i₂‖) / S := by dsimp [t₂]; ring
          rw [h1t]
          have hn2 : ‖ξ i₂‖ ≠ 0 := norm_ne_zero_iff.mpr hz₂
          field_simp [hS_pos.ne', hn2]
        · by_cases hj3 : j = i₃
          · rw [hj3]
            simp only [h13.symm, h23.symm, ite_false, ite_true]
            have heq : S * t₁ / (2 * ‖ξ i₃‖) + S * t₂ / (2 * ‖ξ i₃‖) + 0 =
                S * (1 - t₃) / (2 * ‖ξ i₃‖) := by
              calc S * t₁ / (2 * ‖ξ i₃‖) + S * t₂ / (2 * ‖ξ i₃‖) + 0
                  = S * (t₁ + t₂) / (2 * ‖ξ i₃‖) := by ring
                _ = S * (1 - t₃) / (2 * ‖ξ i₃‖) := by rw [show t₁ + t₂ = 1 - t₃ by linarith]
            rw [heq]
            have h1t : 1 - t₃ = 2 * (w i₃ * ‖ξ i₃‖) / S := by dsimp [t₃]; ring
            rw [h1t]
            have hn3 : ‖ξ i₃‖ ≠ 0 := norm_ne_zero_iff.mpr hz₃
            field_simp [hS_pos.ne', hn3]
          · simp [hj1, hj2, hj3, hzero j hj1 hj2 hj3]
    unfold fWeighted
    have hs1 : (∑ j : Fin m, pWeight i₂ i₃ t₁ j * ‖1 / (z - ξ j)‖) +
          (∑ j : Fin m, pWeight i₃ i₁ t₂ j * ‖1 / (z - ξ j)‖) +
          (∑ j : Fin m, pWeight i₁ i₂ t₃ j * ‖1 / (z - ξ j)‖) =
        ∑ j : Fin m, w j * ‖1 / (z - ξ j)‖ := by
      simp_rw [← Finset.sum_add_distrib, ← add_mul, hw_sum]
    have hs2 : (∑ j : Fin m, (pWeight i₂ i₃ t₁ j : ℂ) * (1 / (z - ξ j))) +
          (∑ j : Fin m, (pWeight i₃ i₁ t₂ j : ℂ) * (1 / (z - ξ j))) +
          (∑ j : Fin m, (pWeight i₁ i₂ t₃ j : ℂ) * (1 / (z - ξ j))) =
        ∑ j : Fin m, (w j : ℂ) * (1 / (z - ξ j)) := by
      simp_rw [← Finset.sum_add_distrib, ← add_mul, ← Complex.ofReal_add, hw_sum]
    have htri : ‖∑ j : Fin m, (w j : ℂ) * (1 / (z - ξ j))‖ ≤
        ‖∑ j : Fin m, (pWeight i₂ i₃ t₁ j : ℂ) * (1 / (z - ξ j))‖ +
          ‖∑ j : Fin m, (pWeight i₃ i₁ t₂ j : ℂ) * (1 / (z - ξ j))‖ +
          ‖∑ j : Fin m, (pWeight i₁ i₂ t₃ j : ℂ) * (1 / (z - ξ j))‖ := by
      rw [← hs2]
      exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    linarith
  have hsuper : EWeighted ξ (pWeight i₂ i₃ t₁) + EWeighted ξ (pWeight i₃ i₁ t₂) +
      EWeighted ξ (pWeight i₁ i₂ t₃) ≤ EWeighted ξ w := by
    unfold EWeighted
    have hm1 := (measurable_fWeighted ξ (pWeight i₂ i₃ t₁)).ennreal_ofReal
    have hm2 := (measurable_fWeighted ξ (pWeight i₃ i₁ t₂)).ennreal_ofReal
    have hsum_int : (∫⁻ z : ℂ, ENNReal.ofReal (fWeighted ξ (pWeight i₂ i₃ t₁) z)) +
          (∫⁻ z : ℂ, ENNReal.ofReal (fWeighted ξ (pWeight i₃ i₁ t₂) z)) +
          (∫⁻ z : ℂ, ENNReal.ofReal (fWeighted ξ (pWeight i₁ i₂ t₃) z)) =
        ∫⁻ z : ℂ, (ENNReal.ofReal (fWeighted ξ (pWeight i₂ i₃ t₁) z) +
          ENNReal.ofReal (fWeighted ξ (pWeight i₃ i₁ t₂) z) +
          ENNReal.ofReal (fWeighted ξ (pWeight i₁ i₂ t₃) z)) := by
      have hm12 : Measurable (fun z : ℂ =>
          ENNReal.ofReal (fWeighted ξ (pWeight i₂ i₃ t₁) z) +
          ENNReal.ofReal (fWeighted ξ (pWeight i₃ i₁ t₂) z)) := hm1.add hm2
      symm; rw [MeasureTheory.lintegral_add_left hm12, MeasureTheory.lintegral_add_left hm1]
    calc _ = (ENNReal.ofReal Real.pi)⁻¹ * ((∫⁻ z, ENNReal.ofReal (fWeighted ξ (pWeight i₂ i₃ t₁) z)) +
            (∫⁻ z, ENNReal.ofReal (fWeighted ξ (pWeight i₃ i₁ t₂) z)) +
            (∫⁻ z, ENNReal.ofReal (fWeighted ξ (pWeight i₁ i₂ t₃) z))) := by ring
      _ = (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z, (ENNReal.ofReal (fWeighted ξ (pWeight i₂ i₃ t₁) z) +
            ENNReal.ofReal (fWeighted ξ (pWeight i₃ i₁ t₂) z) +
            ENNReal.ofReal (fWeighted ξ (pWeight i₁ i₂ t₃) z)) := by rw [hsum_int]
      _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z, ENNReal.ofReal (fWeighted ξ w z) := by
            gcongr with z; exact hsplit_pt z
  have hpair_bd : ∀ a b : Fin m, a ≠ b → ξ a ≠ 0 → ξ b ≠ 0 → ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal ((S * t) * (‖ξ a - ξ b‖ / (‖ξ a‖ + ‖ξ b‖)) * (913 / 1000 : ℝ)) ≤
        EWeighted ξ (pWeight a b t) := by
    intro a b hab hza hzb t ht0
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · have hna : 0 < ‖ξ a‖ := norm_pos_iff.mpr hza
      have hnb : 0 < ‖ξ b‖ := norm_pos_iff.mpr hzb
      have hpw_nn : ∀ j, 0 ≤ pWeight a b t j := fun j => by
        dsimp [pWeight]; split_ifs <;> positivity
      have hpw_zero : ∀ j, j ≠ a → j ≠ b → pWeight a b t j = 0 := fun j hja hjb => by
        simp [pWeight, hja, hjb]
      have hpa : 0 < pWeight a b t a := by simp [pWeight]; positivity
      have hpb : 0 < pWeight a b t b := by simp [pWeight, hab.symm]; positivity
      have hp_eq : pWeight a b t a = S * t / (2 * ‖ξ a‖) := by simp [pWeight]
      have hpb_eq : pWeight a b t b = S * t / (2 * ‖ξ b‖) := by simp [pWeight, hab.symm]
      have hid : 2 * pWeight a b t a * pWeight a b t b / (pWeight a b t a + pWeight a b t b) =
          S * t / (‖ξ a‖ + ‖ξ b‖) := by
        rw [hp_eq, hpb_eq]
        field_simp [hna.ne', hnb.ne', (show ‖ξ a‖ + ‖ξ b‖ ≠ 0 by positivity)]
        ring
      have hpl := EWeighted_pair_lower ξ hpw_nn hab hpw_zero hpa hpb
      have hcoef : (2 * pWeight a b t a * pWeight a b t b / (pWeight a b t a + pWeight a b t b)) *
          ‖ξ a - ξ b‖ * (913 / 1000 : ℝ) =
          (S * t) * (‖ξ a - ξ b‖ / (‖ξ a‖ + ‖ξ b‖)) * (913 / 1000 : ℝ) := by
        rw [hid]; ring
      rwa [hcoef] at hpl
  have hb1 := hpair_bd i₂ i₃ h23 hz₂ hz₃ t₁ ht₁0
  have hb2 := hpair_bd i₃ i₁ h13.symm hz₃ hz₁ t₂ ht₂0
  have hb3 := hpair_bd i₁ i₂ h12 hz₁ hz₂ t₃ ht₃0
  have hsum_enn : ENNReal.ofReal ((Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * S) ≤
      ENNReal.ofReal ((S * t₁) * (‖ξ i₂ - ξ i₃‖ / (‖ξ i₂‖ + ‖ξ i₃‖)) * (913 / 1000 : ℝ)) +
        ENNReal.ofReal ((S * t₂) * (‖ξ i₃ - ξ i₁‖ / (‖ξ i₃‖ + ‖ξ i₁‖)) * (913 / 1000 : ℝ)) +
        ENNReal.ofReal ((S * t₃) * (‖ξ i₁ - ξ i₂‖ / (‖ξ i₁‖ + ‖ξ i₂‖)) * (913 / 1000 : ℝ)) := by
    have hp1 : 0 ≤ (S * t₁) * (‖ξ i₂ - ξ i₃‖ / (‖ξ i₂‖ + ‖ξ i₃‖)) * (913 / 1000 : ℝ) := by positivity
    have hp2 : 0 ≤ (S * t₂) * (‖ξ i₃ - ξ i₁‖ / (‖ξ i₃‖ + ‖ξ i₁‖)) * (913 / 1000 : ℝ) := by positivity
    have hp3 : 0 ≤ (S * t₃) * (‖ξ i₁ - ξ i₂‖ / (‖ξ i₁‖ + ‖ξ i₂‖)) * (913 / 1000 : ℝ) := by positivity
    rw [← ENNReal.ofReal_add hp1 hp2, ← ENNReal.ofReal_add (add_nonneg hp1 hp2) hp3]
    apply ENNReal.ofReal_le_ofReal
    linarith [mul_le_mul_of_nonneg_right hS_ge (by norm_num : (0 : ℝ) ≤ 913 / 1000)]
  rw [hsum_norm]
  exact hsum_enn.trans ((add_le_add (add_le_add hb1 hb2) hb3).trans hsuper)

private lemma weighted_sqrt3_energy_le {m : ℕ} (ξ : Fin m → ℂ) :
    ∀ k : ℕ, ∀ w : Fin m → ℝ,
      (Finset.univ.filter (fun j => 0 < w j)).card ≤ k →
      (∀ j, 0 ≤ w j) → (∑ j : Fin m, (w j : ℂ) * ξ j) = 0 →
      ENNReal.ofReal ((Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, w j * ‖ξ j‖) ≤
        EWeighted ξ w := by
  intro k
  induction k with
  | zero =>
    intro w hk hw _
    have h0 : Finset.univ.filter (fun j => 0 < w j) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    have hsum0 : ∑ j : Fin m, w j * ‖ξ j‖ = 0 := Finset.sum_eq_zero fun j _ => by
      have hj : w j = 0 := by
        by_contra hne
        have hpos : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hne)
        have hmem : j ∈ Finset.univ.filter (fun j => 0 < w j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        rw [h0] at hmem; simp at hmem
      rw [hj, zero_mul]
    rw [hsum0, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  | succ k ih =>
    intro w hk hw hbal
    let S : Finset (Fin m) := Finset.univ.filter (fun j => 0 < w j)
    change S.card ≤ k + 1 at hk
    by_cases hle_k : S.card ≤ k
    · exact ih w hle_k hw hbal
    · have hcard : S.card = k + 1 := by omega
      have hzero : ∀ j, j ∉ S → w j = 0 := fun j hj => by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hw j) (Ne.symm hne)⟩)
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
        have hi₀S : i₀ ∈ S := by rw [hi₀]; exact Finset.mem_singleton_self i₀
        have hi₀_pos : 0 < w i₀ := (Finset.mem_filter.mp hi₀S).2
        have hxi₀ : ξ i₀ = 0 := by
          have hs : ∑ j : Fin m, (w j : ℂ) * ξ j = (w i₀ : ℂ) * ξ i₀ := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
            have hrest : ∑ j ∈ Finset.univ.erase i₀, (w j : ℂ) * ξ j = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hjS : j ∉ S := by rw [hi₀]; simpa using (Finset.mem_erase.mp hj).1
                rw [hzero j hjS, Complex.ofReal_zero, zero_mul]
            rw [hrest, add_zero]
          rw [hs] at hbal
          exact (mul_eq_zero.mp hbal).resolve_left (Complex.ofReal_ne_zero.mpr hi₀_pos.ne')
        have hsum0 : ∑ j : Fin m, w j * ‖ξ j‖ = 0 := Finset.sum_eq_zero fun j _ => by
          by_cases hj : j = i₀
          · subst hj; simp [hxi₀]
          · have hjS : j ∉ S := by rw [hi₀]; simpa using hj
            rw [hzero j hjS, zero_mul]
        rw [hsum0, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
      · by_cases hk1 : k = 1
        · subst hk1
          obtain ⟨i₁, i₂, hne, hi₁₂⟩ := Finset.card_eq_two.mp hcard
          have hi₁S : i₁ ∈ S := by rw [hi₁₂]; simp
          have hi₂S : i₂ ∈ S := by rw [hi₁₂]; simp
          have hi₁ : 0 < w i₁ := (Finset.mem_filter.mp hi₁S).2
          have hi₂ : 0 < w i₂ := (Finset.mem_filter.mp hi₂S).2
          have hz_pair : ∀ j, j ≠ i₁ → j ≠ i₂ → w j = 0 := fun j hj1 hj2 =>
            hzero j (by rw [hi₁₂]; simp [hj1, hj2])
          have hpair_bal : (w i₁ : ℂ) * ξ i₁ + (w i₂ : ℂ) * ξ i₂ = 0 := by
            rw [← hbal, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
            have hi₂m : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
            rw [← Finset.add_sum_erase _ _ hi₂m]
            have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i₂, (w j : ℂ) * ξ j = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have h1 := Finset.mem_erase.mp hj
                have h2 := Finset.mem_erase.mp h1.2
                rw [hz_pair j h2.1 h1.1, Complex.ofReal_zero, zero_mul]
            rw [hrest, add_zero]
          have hid : w i₁ * ‖ξ i₁‖ + w i₂ * ‖ξ i₂‖ =
              (2 * w i₁ * w i₂ / (w i₁ + w i₂)) * ‖ξ i₁ - ξ i₂‖ := by
            have heq1 : (w i₂ : ℂ) * ξ i₂ = -((w i₁ : ℂ) * ξ i₁) := by linear_combination hpair_bal
            have hn21 : w i₂ * ‖ξ i₂‖ = w i₁ * ‖ξ i₁‖ := by
              have hh := congrArg norm heq1
              rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg hi₂.le, Real.norm_of_nonneg hi₁.le] at hh
              exact hh
            have hdiff : (w i₂ : ℂ) * (ξ i₁ - ξ i₂) = ((w i₁ + w i₂ : ℝ) : ℂ) * ξ i₁ := by
              push_cast; linear_combination -heq1
            have hdn : w i₂ * ‖ξ i₁ - ξ i₂‖ = (w i₁ + w i₂) * ‖ξ i₁‖ := by
              have hh := congrArg norm hdiff
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg hi₂.le, Real.norm_of_nonneg (by linarith)] at hh
              exact hh
            have h12_pos : w i₁ + w i₂ ≠ 0 := by linarith
            field_simp [h12_pos]
            nlinarith
          have hsum_norm : ∑ j : Fin m, w j * ‖ξ j‖ = w i₁ * ‖ξ i₁‖ + w i₂ * ‖ξ i₂‖ := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
            have hi₂m : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
            rw [← Finset.add_sum_erase _ _ hi₂m]
            have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i₂, w j * ‖ξ j‖ = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have h1 := Finset.mem_erase.mp hj
                have h2 := Finset.mem_erase.mp h1.2
                rw [hz_pair j h2.1 h1.1, zero_mul]
            rw [hrest, add_zero]
          have hsq3 : Real.sqrt 3 / 2 ≤ 1 := by
            have : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            linarith
          have hle_drop : (Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, w j * ‖ξ j‖ ≤
              (2 * w i₁ * w i₂ / (w i₁ + w i₂)) * ‖ξ i₁ - ξ i₂‖ * (913 / 1000 : ℝ) := by
            have hX0 : 0 ≤ (2 * w i₁ * w i₂ / (w i₁ + w i₂)) * ‖ξ i₁ - ξ i₂‖ * (913 / 1000 : ℝ) := by positivity
            calc (Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, w j * ‖ξ j‖
                = (Real.sqrt 3 / 2 : ℝ) * ((2 * w i₁ * w i₂ / (w i₁ + w i₂)) * ‖ξ i₁ - ξ i₂‖ * (913 / 1000 : ℝ)) := by
                  rw [hsum_norm, hid]; ring
              _ ≤ 1 * ((2 * w i₁ * w i₂ / (w i₁ + w i₂)) * ‖ξ i₁ - ξ i₂‖ * (913 / 1000 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hsq3 hX0
              _ = _ := one_mul _
          exact (ENNReal.ofReal_le_ofReal hle_drop).trans
            (EWeighted_pair_lower ξ hw hne hz_pair hi₁ hi₂)
        · by_cases hk2 : k = 2
          · subst hk2
            have h3 : S.card = 3 := hcard
            rw [Finset.card_eq_three] at h3
            obtain ⟨i₁, i₂, i₃, h12, h13, h23, hi₁₂₃⟩ := h3
            have hi₁S : i₁ ∈ S := by rw [hi₁₂₃]; simp
            have hi₂S : i₂ ∈ S := by rw [hi₁₂₃]; simp
            have hi₃S : i₃ ∈ S := by rw [hi₁₂₃]; simp
            have hi₁ : 0 < w i₁ := (Finset.mem_filter.mp hi₁S).2
            have hi₂ : 0 < w i₂ := (Finset.mem_filter.mp hi₂S).2
            have hi₃ : 0 < w i₃ := (Finset.mem_filter.mp hi₃S).2
            have hzero3 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → w j = 0 := fun j h1 h2 h3 =>
              hzero j (by rw [hi₁₂₃]; simp [h1, h2, h3])
            by_cases hxi_zero : ξ i₁ = 0 ∨ ξ i₂ = 0 ∨ ξ i₃ = 0
            · have hdrop_case : ∀ i₀ ∈ S, ξ i₀ = 0 →
                  ENNReal.ofReal ((Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, w j * ‖ξ j‖) ≤
                    EWeighted ξ w := by
                intro i₀ hi₀S hxi₀
                let w' : Fin m → ℝ := fun j => if j = i₀ then 0 else w j
                have hw' : ∀ j, 0 ≤ w' j := fun j => by dsimp [w']; split_ifs <;> [exact le_rfl; exact hw j]
                have hbal' : ∑ j : Fin m, (w' j : ℂ) * ξ j = 0 := by
                  rw [← hbal]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp [w']; split_ifs with hj
                  · subst hj; simp [hxi₀]
                  · rfl
                have hsum_eq' : ∑ j : Fin m, w' j * ‖ξ j‖ = ∑ j : Fin m, w j * ‖ξ j‖ := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp [w']; split_ifs with hj
                  · subst hj; simp [hxi₀]
                  · rfl
                have hcard' : (Finset.univ.filter (fun j => 0 < w' j)).card ≤ 2 := by
                  have hsub : Finset.univ.filter (fun j => 0 < w' j) ⊆ S.erase i₀ := by
                    intro j hj
                    rw [Finset.mem_filter] at hj
                    dsimp [w'] at hj
                    split_ifs at hj with hji
                    · linarith [hj.2]
                    · exact Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩⟩
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem hi₀S, hcard] at hle
                  exact hle
                calc _ = ENNReal.ofReal ((Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, w' j * ‖ξ j‖) := by
                      rw [hsum_eq']
                  _ ≤ EWeighted ξ w' := ih w' hcard' hw' hbal'
                  _ ≤ EWeighted ξ w := EWeighted_drop_point ξ hw i₀
              rcases hxi_zero with h | h | h
              · exact hdrop_case i₁ (by rw [hi₁₂₃]; simp) h
              · exact hdrop_case i₂ (by rw [hi₁₂₃]; simp) h
              · exact hdrop_case i₃ (by rw [hi₁₂₃]; simp) h
            · push_neg at hxi_zero
              exact EWeighted_three_pair_split ξ h12 h13 h23 hzero3 hi₁ hi₂ hi₃
                hxi_zero.1 hxi_zero.2.1 hxi_zero.2.2 hbal
          · have hk3 : 4 ≤ S.card := by omega
            let L : (S → ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
              { toFun := fun v =>
                  (∑ i : S, v i, ∑ i : S, v i * (ξ i.1).re, ∑ i : S, v i * (ξ i.1).im)
                map_add' := fun u v => by
                  ext <;> simp [add_mul, Finset.sum_add_distrib]
                map_smul' := fun c u => by
                  ext <;> simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
            have hfr1 : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
              simp [Module.finrank_prod, Module.finrank_self]
            have hfr2 : Module.finrank ℝ (S → ℝ) = S.card := by
              rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
            have hrk := LinearMap.finrank_range_add_finrank_ker L
            have hr_le : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (ℝ × ℝ × ℝ) :=
              Submodule.finrank_le _
            have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
            have hker_ne : LinearMap.ker L ≠ ⊥ := by
              intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
            obtain ⟨d₀, hd₀_ker, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
            rw [LinearMap.mem_ker] at hd₀_ker
            let d : Fin m → ℝ := fun j => if h : j ∈ S then d₀ ⟨j, h⟩ else 0
            have hd_re : ∑ j ∈ S, d j * (ξ j).re = 0 := by
              have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hd₀_ker
              dsimp [L] at h1
              rw [← h1, ← Finset.sum_coe_sort S (fun j => d j * (ξ j).re)]
              refine Finset.sum_congr rfl fun j _ => ?_; simp [d, j.2]
            have hd_im : ∑ j ∈ S, d j * (ξ j).im = 0 := by
              have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hd₀_ker
              dsimp [L] at h1
              rw [← h1, ← Finset.sum_coe_sort S (fun j => d j * (ξ j).im)]
              refine Finset.sum_congr rfl fun j _ => ?_; simp [d, j.2]
            have hd_cbal : ∑ j : Fin m, (d j : ℂ) * ξ j = 0 := by
              have hsub : ∑ j : Fin m, (d j : ℂ) * ξ j = ∑ j ∈ S, (d j : ℂ) * ξ j := by
                symm; apply Finset.sum_subset (Finset.subset_univ S)
                intro j _ hjS
                simp [d, hjS]
              rw [hsub]
              apply Complex.ext
              · simpa [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hd_re
              · simpa [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using hd_im
            have hd_sum0 : ∑ j ∈ S, d j = 0 := by
              have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hd₀_ker
              dsimp [L] at h1
              rw [← h1, ← Finset.sum_coe_sort S d]
              refine Finset.sum_congr rfl fun j _ => ?_; simp [d, j.2]
            have hd_ne : ∃ j ∈ S, d j ≠ 0 := by
              by_contra hall
              push_neg at hall
              apply hd₀_ne
              funext ⟨j, hj⟩
              simpa [d, hj] using hall j hj
            let S_neg : Finset (Fin m) := S.filter (fun j => d j < 0)
            let S_pos : Finset (Fin m) := S.filter (fun j => 0 < d j)
            have hSneg_ne : S_neg.Nonempty := by
              by_contra hnone
              rw [Finset.not_nonempty_iff_eq_empty] at hnone
              have hnn : ∀ j ∈ S, 0 ≤ d j := fun j hj => by
                by_contra hlt
                have hmem : j ∈ S_neg := Finset.mem_filter.mpr ⟨hj, not_le.mp hlt⟩
                rw [hnone] at hmem; simp at hmem
              have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hd_sum0
              obtain ⟨j, hjS, hjd⟩ := hd_ne
              exact hjd (hall0 j hjS)
            have hSpos_ne : S_pos.Nonempty := by
              by_contra hnone
              rw [Finset.not_nonempty_iff_eq_empty] at hnone
              have hnp : ∀ j ∈ S, d j ≤ 0 := fun j hj => by
                by_contra hgt
                have hmem : j ∈ S_pos := Finset.mem_filter.mpr ⟨hj, not_le.mp hgt⟩
                rw [hnone] at hmem; simp at hmem
              have hall0 : ∀ j ∈ S, -d j = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hnp j hj))).mp
                (by rw [Finset.sum_neg_distrib, hd_sum0, neg_zero])
              obtain ⟨j, hjS, hjd⟩ := hd_ne
              exact hjd (neg_eq_zero.mp (hall0 j hjS))
            obtain ⟨i₁, hi₁, hmin₁⟩ := Finset.exists_min_image S_neg (fun j => w j / (-d j)) hSneg_ne
            obtain ⟨i₂, hi₂, hmin₂⟩ := Finset.exists_min_image S_pos (fun j => w j / d j) hSpos_ne
            let t₁ : ℝ := w i₁ / (-d i₁)
            let t₂ : ℝ := w i₂ / d i₂
            have hi₁S : i₁ ∈ S := (Finset.mem_filter.mp hi₁).1
            have hd₁ : d i₁ < 0 := (Finset.mem_filter.mp hi₁).2
            have hi₂S : i₂ ∈ S := (Finset.mem_filter.mp hi₂).1
            have hd₂ : 0 < d i₂ := (Finset.mem_filter.mp hi₂).2
            have ht₁_pos : 0 < t₁ := div_pos (Finset.mem_filter.mp hi₁S).2 (neg_pos.mpr hd₁)
            have ht₂_pos : 0 < t₂ := div_pos (Finset.mem_filter.mp hi₂S).2 hd₂
            let w₁ : Fin m → ℝ := fun j => w j + t₁ * d j
            let w₂ : Fin m → ℝ := fun j => w j - t₂ * d j
            have hw₁_nn : ∀ j, 0 ≤ w₁ j := fun j => by
              dsimp [w₁]
              by_cases hjS : j ∈ S
              · by_cases hdj : d j < 0
                · have hle := hmin₁ j (Finset.mem_filter.mpr ⟨hjS, hdj⟩)
                  have hpos : 0 < -d j := neg_pos.mpr hdj
                  have hh : t₁ * (-d j) ≤ w j := (le_div_iff₀ hpos).mp hle
                  linarith
                · have hnn : 0 ≤ d j := not_lt.mp hdj
                  exact add_nonneg (hw j) (mul_nonneg ht₁_pos.le hnn)
              · simp [d, hjS, hzero j hjS]
            have hw₂_nn : ∀ j, 0 ≤ w₂ j := fun j => by
              dsimp [w₂]
              by_cases hjS : j ∈ S
              · by_cases hdj : 0 < d j
                · have hle := hmin₂ j (Finset.mem_filter.mpr ⟨hjS, hdj⟩)
                  have hh : t₂ * d j ≤ w j := (le_div_iff₀ hdj).mp hle
                  linarith
                · have hnp : d j ≤ 0 := not_lt.mp hdj
                  have : 0 ≤ -(t₂ * d j) := by
                    rw [← mul_neg]; exact mul_nonneg ht₂_pos.le (neg_nonneg.mpr hnp)
                  linarith [hw j]
              · simp [d, hjS, hzero j hjS]
            have hw₁_zero : w₁ i₁ = 0 := by
              dsimp [w₁, t₁]; field_simp [hd₁.ne]; ring
            have hw₂_zero : w₂ i₂ = 0 := by
              dsimp [w₂, t₂]; field_simp [hd₂.ne']; ring
            have hS₁_le : (Finset.univ.filter (fun j => 0 < w₁ j)).card ≤ k := by
              have hsub : Finset.univ.filter (fun j => 0 < w₁ j) ⊆ S.erase i₁ := by
                intro j hj
                rw [Finset.mem_filter] at hj
                have hjS : j ∈ S := by
                  by_contra hn
                  have : w₁ j = 0 := by simp [w₁, d, hn, hzero j hn]
                  linarith [hj.2]
                have hne : j ≠ i₁ := by
                  intro h; subst h; linarith [hj.2, hw₁_zero]
                exact Finset.mem_erase.mpr ⟨hne, hjS⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hi₁S, hcard] at hle
              exact hle
            have hS₂_le : (Finset.univ.filter (fun j => 0 < w₂ j)).card ≤ k := by
              have hsub : Finset.univ.filter (fun j => 0 < w₂ j) ⊆ S.erase i₂ := by
                intro j hj
                rw [Finset.mem_filter] at hj
                have hjS : j ∈ S := by
                  by_contra hn
                  have : w₂ j = 0 := by simp [w₂, d, hn, hzero j hn]
                  linarith [hj.2]
                have hne : j ≠ i₂ := by
                  intro h; subst h; linarith [hj.2, hw₂_zero]
                exact Finset.mem_erase.mpr ⟨hne, hjS⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hi₂S, hcard] at hle
              exact hle
            have hbal₁ : ∑ j : Fin m, (w₁ j : ℂ) * ξ j = 0 := by
              dsimp [w₁]
              simp_rw [Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc,
                Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [hbal, hd_cbal, mul_zero, add_zero]
            have hbal₂ : ∑ j : Fin m, (w₂ j : ℂ) * ξ j = 0 := by
              dsimp [w₂]
              simp_rw [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc,
                Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [hbal, hd_cbal, mul_zero, sub_zero]
            have h1 := ih w₁ hS₁_le hw₁_nn hbal₁
            have h2 := ih w₂ hS₂_le hw₂_nn hbal₂
            let θ : ℝ := t₂ / (t₁ + t₂)
            have hθ0 : 0 ≤ θ := div_nonneg ht₂_pos.le (by linarith)
            have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            have h1mθ : 1 - θ = t₁ / (t₁ + t₂) := by
              dsimp [θ]; field_simp [(show t₁ + t₂ ≠ 0 by linarith)]; ring
            have hcomb : ∀ j : Fin m, θ * w₁ j + (1 - θ) * w₂ j = w j := fun j => by
              dsimp [w₁, w₂]; rw [h1mθ]; dsimp [θ]
              field_simp [(show t₁ + t₂ ≠ 0 by linarith)]; ring
            have hconc := EWeighted_concave ξ hw₁_nn hw₂_nn hθ0 hθ1
            have hcomb_eq : EWeighted ξ (fun j => θ * w₁ j + (1 - θ) * w₂ j) = EWeighted ξ w := by
              congr 1; funext j; exact hcomb j
            rw [hcomb_eq] at hconc
            have hsum_comb : ∑ j : Fin m, w j * ‖ξ j‖ =
                θ * (∑ j : Fin m, w₁ j * ‖ξ j‖) + (1 - θ) * (∑ j : Fin m, w₂ j * ‖ξ j‖) := by
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, ← add_mul, hcomb]
            have hc_nn : (0 : ℝ) ≤ (Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) := by positivity
            have hs1_nn : 0 ≤ ∑ j : Fin m, w₁ j * ‖ξ j‖ :=
              Finset.sum_nonneg fun j _ => mul_nonneg (hw₁_nn j) (norm_nonneg _)
            have hs2_nn : 0 ≤ ∑ j : Fin m, w₂ j * ‖ξ j‖ :=
              Finset.sum_nonneg fun j _ => mul_nonneg (hw₂_nn j) (norm_nonneg _)
            calc ENNReal.ofReal ((Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, w j * ‖ξ j‖)
                = ENNReal.ofReal θ *
                    ENNReal.ofReal ((Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, w₁ j * ‖ξ j‖) +
                  ENNReal.ofReal (1 - θ) *
                    ENNReal.ofReal ((Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, w₂ j * ‖ξ j‖) := by
                  rw [← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_mul (by linarith),
                    ← ENNReal.ofReal_add (mul_nonneg hθ0 (mul_nonneg hc_nn hs1_nn))
                      (mul_nonneg (by linarith) (mul_nonneg hc_nn hs2_nn))]
                  congr 1; rw [hsum_comb]; ring
              _ ≤ ENNReal.ofReal θ * EWeighted ξ w₁ + ENNReal.ofReal (1 - θ) * EWeighted ξ w₂ := by gcongr
              _ ≤ EWeighted ξ w := hconc

private lemma single_root_energy_le {m : ℕ} (hm : 2 ≤ m) (ξ : Fin m → ℂ)
    (hzero : (∑ j : Fin m, ξ j) = 0) (i : Fin m) :
    ENNReal.ofReal ((913 / 500 : ℝ) * ‖ξ i‖) ≤
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖) := by
  have hmR : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
  let t : ℝ := (m : ℝ) - 1
  have ht : 0 < t := hmR
  let S : Finset (Fin m) := Finset.univ.erase i
  have hS_cardR : (S.card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hpt : ∀ z : ℂ,
      t⁻¹ * ∑ j ∈ S, f2 t (ξ i) (ξ j) z ≤
        (∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖ := by
    intro z
    let w : Fin m → ℂ := fun j => 1 / (z - ξ j)
    have hs_w : ∑ j : Fin m, w j = ((t : ℂ)⁻¹) * ∑ j ∈ S, (w i + (t : ℂ) * w j) := by
      have h1 : ∑ j : Fin m, w j = w i + ∑ j ∈ S, w j := by
        rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
      have h2 : ∑ j ∈ S, (w i + (t : ℂ) * w j) = (S.card : ℂ) * w i + (t : ℂ) * ∑ j ∈ S, w j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hSC : (S.card : ℂ) = (t : ℂ) := by dsimp [t]; exact_mod_cast hS_cardR
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      rw [h1, h2, hSC]; field_simp [htC]
    have hs_n : ∑ j : Fin m, ‖w j‖ = t⁻¹ * ∑ j ∈ S, (‖w i‖ + t * ‖w j‖) := by
      have h1 : ∑ j : Fin m, ‖w j‖ = ‖w i‖ + ∑ j ∈ S, ‖w j‖ := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => ‖w j‖) (Finset.mem_univ i)]
      have h2 : ∑ j ∈ S, (‖w i‖ + t * ‖w j‖) = (S.card : ℝ) * ‖w i‖ + t * ∑ j ∈ S, ‖w j‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hSR : (S.card : ℝ) = t := hS_cardR
      rw [h1, h2, hSR]; field_simp [ht.ne']
    have hnorm_le : ‖∑ j : Fin m, w j‖ ≤ t⁻¹ * ∑ j ∈ S, ‖w i + (t : ℂ) * w j‖ := by
      rw [hs_w, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr ht.le)
    have hsub : t⁻¹ * ∑ j ∈ S, f2 t (ξ i) (ξ j) z =
        (∑ j : Fin m, ‖w j‖) - t⁻¹ * ∑ j ∈ S, ‖w i + (t : ℂ) * w j‖ := by
      rw [hs_n, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
    linarith
  have hsum_xi : (m : ℝ) * ‖ξ i‖ ≤ ∑ j ∈ S, ‖ξ j - ξ i‖ := by
    have hfull : ∑ j : Fin m, (ξ j - ξ i) = -((m : ℂ) * ξ i) := by
      rw [Finset.sum_sub_distrib, hzero, zero_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have h1 := norm_sum_le Finset.univ (fun j : Fin m => ξ j - ξ i)
    rw [hfull, norm_neg, norm_mul, Complex.norm_natCast,
      ← Finset.add_sum_erase Finset.univ (fun j => ‖ξ j - ξ i‖) (Finset.mem_univ i),
      sub_self, norm_zero, zero_add] at h1
    exact h1
  have hpull : ENNReal.ofReal t⁻¹ * ∑ j ∈ S, E2 t (ξ i) (ξ j) =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (t⁻¹ * ∑ j ∈ S, f2 t (ξ i) (ξ j) z) := by
    have hsum_in : ∀ z : ℂ, ENNReal.ofReal (t⁻¹ * ∑ j ∈ S, f2 t (ξ i) (ξ j) z) =
        ENNReal.ofReal t⁻¹ * ∑ j ∈ S, ENNReal.ofReal (f2 t (ξ i) (ξ j) z) := fun z => by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
        ENNReal.ofReal_sum_of_nonneg fun j _ => f2_nonneg ht.le _ _ _]
    simp_rw [hsum_in]
    rw [MeasureTheory.lintegral_const_mul _ (Finset.measurable_sum S fun j _ =>
        (measurable_f2 t (ξ i) (ξ j)).ennreal_ofReal),
      MeasureTheory.lintegral_finsetSum S fun j _ => (measurable_f2 t (ξ i) (ξ j)).ennreal_ofReal]
    unfold E2; simp_rw [← Finset.mul_sum]; ring
  have hscale : ENNReal.ofReal t⁻¹ * ∑ j ∈ S, E2 t (ξ i) (ξ j) =
      ENNReal.ofReal (t⁻¹ * ∑ j ∈ S, ‖ξ j - ξ i‖) * E2 t 0 1 := by
    have hstep1 : ∑ j ∈ S, E2 t (ξ i) (ξ j) = ∑ j ∈ S, (ENNReal.ofReal ‖ξ j - ξ i‖ * E2 t 0 1) :=
      Finset.sum_congr rfl fun j _ => E2_scale ht.le (ξ i) (ξ j)
    rw [hstep1, ← Finset.sum_mul, ← mul_assoc,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
  calc ENNReal.ofReal ((913 / 500 : ℝ) * ‖ξ i‖)
      = ENNReal.ofReal (t⁻¹ * ((m : ℝ) * ‖ξ i‖) * (2 * t / (1 + t))) * ENNReal.ofReal (913 / 1000 : ℝ) := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [t]; field_simp [ht.ne', hm_ne]; ring
    _ ≤ ENNReal.ofReal ((t⁻¹ * ∑ j ∈ S, ‖ξ j - ξ i‖) * (2 * t / (1 + t))) * E2 1 0 1 := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_xi (inv_nonneg.mpr ht.le)) (by positivity)))
          E2_one_ge_913
    _ = ENNReal.ofReal (t⁻¹ * ∑ j ∈ S, ‖ξ j - ξ i‖) * (ENNReal.ofReal (2 * t / (1 + t)) * E2 1 0 1) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr ht.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)), mul_assoc]
    _ ≤ ENNReal.ofReal (t⁻¹ * ∑ j ∈ S, ‖ξ j - ξ i‖) * E2 t 0 1 := by
        gcongr; exact E2_symm_weight ht
    _ = (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (t⁻¹ * ∑ j ∈ S, f2 t (ξ i) (ξ j) z) := by
        rw [← hscale, hpull]
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖) := by
        gcongr with z; exact hpt z

private lemma subset_energy_sum_le {m : ℕ} (ξ : Fin m → ℂ) (hzero : (∑ j : Fin m, ξ j) = 0)
    (A : ℝ) (hA : 0 < A)
    (hE : (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖) ≤
      ENNReal.ofReal ((913 / 500 : ℝ) * A))
    (S : Finset (Fin m)) (hs1 : 1 ≤ S.card) (hs2 : S.card < m) :
    ∑ i ∈ S, ‖ξ i‖ ≤ A + 2 * A * ((S.card : ℝ) - 1) / ((m : ℝ) - (S.card : ℝ)) := by
  let h : ℕ := S.card
  let Sc : Finset (Fin m) := Finset.univ \ S
  have hSc_card : Sc.card = m - h := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hmh_pos : (0 : ℝ) < (m : ℝ) - (h : ℝ) := by
    have : (h : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hs2
    linarith
  let t : ℝ := ((m : ℝ) - (h : ℝ)) / (h : ℝ)
  have ht : 0 < t := div_pos hmh_pos hh_pos
  have hpt : ∀ z : ℂ,
      ((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, f2 t (ξ i) (ξ j) z ≤
        (∑ k : Fin m, ‖1 / (z - ξ k)‖) - ‖∑ k : Fin m, 1 / (z - ξ k)‖ := by
    intro z
    let w : Fin m → ℂ := fun k => 1 / (z - ξ k)
    have huniv : Finset.univ = S ∪ Sc := (Finset.union_sdiff_of_subset (Finset.subset_univ S)).symm
    have hdisj : Disjoint S Sc := disjoint_sdiff_self_right
    have hs_w : ∑ k : Fin m, w k =
        ((((m : ℝ) - (h : ℝ) : ℝ) : ℂ)⁻¹) * ∑ i ∈ S, ∑ j ∈ Sc, (w i + (t : ℂ) * w j) := by
      have h1 : ∑ k : Fin m, w k = ∑ i ∈ S, w i + ∑ j ∈ Sc, w j := by
        rw [huniv, Finset.sum_union hdisj]
      have h2 : ∑ i ∈ S, ∑ j ∈ Sc, (w i + (t : ℂ) * w j) =
          (Sc.card : ℂ) * ∑ i ∈ S, w i + ((S.card : ℂ) * (t : ℂ)) * ∑ j ∈ Sc, w j := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hScC : (Sc.card : ℂ) = (((m : ℝ) - (h : ℝ) : ℝ) : ℂ) := by
        rw [hSc_card, Nat.cast_sub hs2.le]; push_cast; rfl
      have hSt : (S.card : ℂ) * (t : ℂ) = (((m : ℝ) - (h : ℝ) : ℝ) : ℂ) := by
        have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh_pos.ne'
        rw [show (S.card : ℂ) = (h : ℂ) from rfl]
        dsimp only [t]; push_cast; field_simp [hhC]
      have hmhC : (((m : ℝ) - (h : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmh_pos.ne'
      rw [h1, h2, hScC, hSt]; field_simp [hmhC]
    have hs_n : ∑ k : Fin m, ‖w k‖ =
        ((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, (‖w i‖ + t * ‖w j‖) := by
      have h1 : ∑ k : Fin m, ‖w k‖ = ∑ i ∈ S, ‖w i‖ + ∑ j ∈ Sc, ‖w j‖ := by
        rw [huniv, Finset.sum_union hdisj]
      have h2 : ∑ i ∈ S, ∑ j ∈ Sc, (‖w i‖ + t * ‖w j‖) =
          (Sc.card : ℝ) * ∑ i ∈ S, ‖w i‖ + ((S.card : ℝ) * t) * ∑ j ∈ Sc, ‖w j‖ := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hScR : (Sc.card : ℝ) = (m : ℝ) - (h : ℝ) := by
        rw [hSc_card, Nat.cast_sub hs2.le]
      have hStR : (S.card : ℝ) * t = (m : ℝ) - (h : ℝ) := by
        rw [show (S.card : ℝ) = (h : ℝ) from rfl]
        dsimp only [t]; field_simp [hh_pos.ne']
      rw [h1, h2, hScR, hStR]; field_simp [hmh_pos.ne']
    have hnorm_le : ‖∑ k : Fin m, w k‖ ≤
        ((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, ‖w i + (t : ℂ) * w j‖ := by
      rw [hs_w, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hmh_pos.le]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (inv_nonneg.mpr hmh_pos.le)
      exact Finset.sum_le_sum fun i _ => norm_sum_le _ _
    have hsub : ((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, f2 t (ξ i) (ξ j) z =
        (∑ k : Fin m, ‖w k‖) - ((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, ‖w i + (t : ℂ) * w j‖ := by
      rw [hs_n, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold f2; dsimp [w]
    linarith
  have hE_diff : ENNReal.ofReal (((m : ℝ) - (h : ℝ))⁻¹ * (∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖) *
      (2 * t / (1 + t)) * (913 / 1000 : ℝ)) ≤ ENNReal.ofReal ((913 / 500 : ℝ) * A) := by
    have hpull : ENNReal.ofReal ((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, E2 t (ξ i) (ξ j) =
        (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
          (((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, f2 t (ξ i) (ξ j) z) := by
      have hsum_in : ∀ z : ℂ,
          ENNReal.ofReal (((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, f2 t (ξ i) (ξ j) z) =
          ENNReal.ofReal ((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, ENNReal.ofReal (f2 t (ξ i) (ξ j) z) := fun z => by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hmh_pos.le),
          ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => f2_nonneg ht.le _ _ _]
        congr 1; exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun j _ => f2_nonneg ht.le _ _ _
      simp_rw [hsum_in]
      rw [MeasureTheory.lintegral_const_mul _ (Finset.measurable_sum S fun i _ =>
          Finset.measurable_sum Sc fun j _ => (measurable_f2 t (ξ i) (ξ j)).ennreal_ofReal),
        MeasureTheory.lintegral_finsetSum S fun i _ => Finset.measurable_sum Sc fun j _ =>
          (measurable_f2 t (ξ i) (ξ j)).ennreal_ofReal]
      simp_rw [MeasureTheory.lintegral_finsetSum Sc fun j _ => (measurable_f2 t _ _).ennreal_ofReal]
      unfold E2; simp_rw [← Finset.mul_sum]; ring
    have hscale : ENNReal.ofReal ((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, E2 t (ξ i) (ξ j) =
        ENNReal.ofReal (((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖) * E2 t 0 1 := by
      have h1 : ∑ i ∈ S, ∑ j ∈ Sc, E2 t (ξ i) (ξ j) =
          ∑ i ∈ S, ∑ j ∈ Sc, (ENNReal.ofReal ‖ξ j - ξ i‖ * E2 t 0 1) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => E2_scale ht.le (ξ i) (ξ j)
      simp_rw [h1, ← Finset.sum_mul, ← mul_assoc]
      congr 1
      have hof : (∑ i ∈ S, ∑ j ∈ Sc, ENNReal.ofReal ‖ξ j - ξ i‖) =
          ENNReal.ofReal (∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _]
        exact Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _).symm
      rw [hof, ← ENNReal.ofReal_mul (inv_nonneg.mpr hmh_pos.le)]
    calc _ = ENNReal.ofReal (((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖) *
            (ENNReal.ofReal (2 * t / (1 + t)) * ENNReal.ofReal (913 / 1000 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖) * E2 t 0 1 := by
          gcongr
          calc ENNReal.ofReal (2 * t / (1 + t)) * ENNReal.ofReal (913 / 1000 : ℝ)
              ≤ ENNReal.ofReal (2 * t / (1 + t)) * E2 1 0 1 := by gcongr; exact E2_one_ge_913
            _ ≤ E2 t 0 1 := E2_symm_weight ht
      _ = (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
            (((m : ℝ) - (h : ℝ))⁻¹ * ∑ i ∈ S, ∑ j ∈ Sc, f2 t (ξ i) (ξ j) z) := by rw [← hscale, hpull]
      _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
            ((∑ k : Fin m, ‖1 / (z - ξ k)‖) - ‖∑ k : Fin m, 1 / (z - ξ k)‖) := by
          gcongr with z; exact hpt z
      _ ≤ ENNReal.ofReal ((913 / 500 : ℝ) * A) := hE
  have hreal_diff : ((m : ℝ) - (h : ℝ))⁻¹ * (∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖) *
      (2 * t / (1 + t)) * (913 / 1000 : ℝ) ≤ (913 / 500 : ℝ) * A :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hE_diff
  have hsum_bd : ∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖ ≤ (m : ℝ) * A := by
    have hcoeff : ((m : ℝ) - (h : ℝ))⁻¹ * (2 * t / (1 + t)) * (913 / 1000 : ℝ) =
        (913 / 500 : ℝ) / (m : ℝ) := by
      dsimp [t]; field_simp [hmh_pos.ne', hh_pos.ne', hm_pos.ne']; ring
    have hlin : (∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖) * ((913 / 500 : ℝ) / (m : ℝ)) ≤
        (913 / 500 : ℝ) * A := by
      linarith [show ((m : ℝ) - (h : ℝ))⁻¹ * (∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖) * (2 * t / (1 + t)) *
          (913 / 1000 : ℝ) = (∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖) * ((913 / 500 : ℝ) / (m : ℝ)) by
        linear_combination (∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖) * hcoeff]
    have hpos_c : (0 : ℝ) < (913 / 500 : ℝ) / (m : ℝ) := by positivity
    rw [← le_div_iff₀ hpos_c] at hlin
    calc ∑ i ∈ S, ∑ j ∈ Sc, ‖ξ j - ξ i‖ ≤ (913 / 500 : ℝ) * A / ((913 / 500 : ℝ) / (m : ℝ)) := hlin
      _ = (m : ℝ) * A := by field_simp [hm_pos.ne']
  let v : ℂ := (((m : ℝ) - (h : ℝ))⁻¹ : ℝ) • ∑ j ∈ Sc, ξ j
  have hv_eq : (((m : ℝ) - (h : ℝ) : ℝ) : ℂ) * v = -∑ i ∈ S, ξ i := by
    have huniv : Finset.univ = S ∪ Sc := (Finset.union_sdiff_of_subset (Finset.subset_univ S)).symm
    have hs_zero : ∑ i ∈ S, ξ i + ∑ j ∈ Sc, ξ j = 0 := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, ← huniv, hzero]
    dsimp [v]
    have hmhC : (((m : ℝ) - (h : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmh_pos.ne'
    rw [Complex.ofReal_inv]
    field_simp [hmhC]
    linear_combination hs_zero
  have hy_bd : ((m : ℝ) - (h : ℝ)) * ∑ i ∈ S, ‖ξ i - v‖ ≤ (m : ℝ) * A := by
    have hpt_v : ∀ i ∈ S, ((m : ℝ) - (h : ℝ)) * ‖ξ i - v‖ ≤ ∑ j ∈ Sc, ‖ξ j - ξ i‖ := fun i _ => by
      have hid_s : ∑ j ∈ Sc, (ξ i - ξ j) = (((m : ℝ) - (h : ℝ) : ℝ) : ℂ) * (ξ i - v) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hSc_card, nsmul_eq_mul,
          Nat.cast_sub hs2.le]
        push_cast
        have : ∑ j ∈ Sc, ξ j = (((m : ℝ) - (h : ℝ) : ℝ) : ℂ) * v := by
          have huniv : Finset.univ = S ∪ Sc := (Finset.union_sdiff_of_subset (Finset.subset_univ S)).symm
          have hs_zero : ∑ i ∈ S, ξ i + ∑ j ∈ Sc, ξ j = 0 := by
            rw [← Finset.sum_union disjoint_sdiff_self_right, ← huniv, hzero]
          rw [hv_eq, eq_neg_of_add_eq_zero_right hs_zero]
        rw [this, show (S.card : ℂ) = (h : ℂ) from rfl,
          show (((m : ℝ) - (h : ℝ) : ℝ) : ℂ) = (m : ℂ) - (h : ℂ) from by push_cast; rfl]; ring
      calc ((m : ℝ) - (h : ℝ)) * ‖ξ i - v‖
          = ‖(((m : ℝ) - (h : ℝ) : ℝ) : ℂ) * (ξ i - v)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmh_pos.le]
        _ = ‖∑ j ∈ Sc, (ξ i - ξ j)‖ := by rw [hid_s]
        _ ≤ ∑ j ∈ Sc, ‖ξ i - ξ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Sc, ‖ξ j - ξ i‖ := Finset.sum_congr rfl fun j _ => norm_sub_rev _ _
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hpt_v).trans hsum_bd
  have hy_sum : ∑ i ∈ S, (ξ i - v) = -((m : ℂ) * v) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, show (S.card : ℂ) = (h : ℂ) from rfl]
    have hv_eq' := hv_eq
    rw [show (((m : ℝ) - (h : ℝ) : ℝ) : ℂ) = (m : ℂ) - (h : ℂ) from by push_cast; rfl] at hv_eq'
    linear_combination hv_eq'
  have hv_expr : v = -((m : ℂ)⁻¹) * ∑ i ∈ S, (ξ i - v) := by
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hy_sum]; field_simp [hmC]
  have hxi_bd : ∀ i ∈ S, ‖ξ i‖ ≤ (1 - (m : ℝ)⁻¹) * ‖ξ i - v‖ + (m : ℝ)⁻¹ * ∑ l ∈ S.erase i, ‖ξ l - v‖ := by
    intro i hi
    have hsplit : ξ i = ((1 - (m : ℝ)⁻¹ : ℝ) : ℂ) * (ξ i - v) -
        (((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l ∈ S.erase i, (ξ l - v) := by
      have hs : ∑ l ∈ S, (ξ l - v) = (ξ i - v) + ∑ l ∈ S.erase i, (ξ l - v) :=
        (Finset.add_sum_erase S (fun l => ξ l - v) hi).symm
      have hv_step : (ξ i - v) + v = (ξ i - v) - ((m : ℂ)⁻¹) * ∑ l ∈ S, (ξ l - v) := by
        nth_rw 2 [hv_expr]; ring
      calc ξ i = (ξ i - v) + v := by ring
        _ = (ξ i - v) - ((m : ℂ)⁻¹) * ∑ l ∈ S, (ξ l - v) := hv_step
        _ = ((1 - (m : ℝ)⁻¹ : ℝ) : ℂ) * (ξ i - v) -
              (((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l ∈ S.erase i, (ξ l - v) := by
            rw [hs]; push_cast; ring
    have h1m : 0 ≤ 1 - (m : ℝ)⁻¹ := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith [inv_le_one_of_one_le₀ this]
    have hre_split : ((1 - (m : ℝ)⁻¹ : ℝ) : ℂ) * (ξ i - v) - (((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l ∈ S.erase i, (ξ l - v) =
        ((1 - (m : ℝ)⁻¹ : ℝ) : ℂ) * (ξ i - v) + (-(((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l ∈ S.erase i, (ξ l - v)) := by ring
    calc ‖ξ i‖ = ‖((1 - (m : ℝ)⁻¹ : ℝ) : ℂ) * (ξ i - v) +
            (-(((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l ∈ S.erase i, (ξ l - v))‖ := by
          conv_lhs => rw [hsplit, hre_split]
      _ ≤ ‖((1 - (m : ℝ)⁻¹ : ℝ) : ℂ) * (ξ i - v)‖ +
            ‖-(((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l ∈ S.erase i, (ξ l - v)‖ := norm_add_le _ _
      _ = (1 - (m : ℝ)⁻¹) * ‖ξ i - v‖ + (m : ℝ)⁻¹ * ‖∑ l ∈ S.erase i, (ξ l - v)‖ := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg h1m, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      _ ≤ (1 - (m : ℝ)⁻¹) * ‖ξ i - v‖ + (m : ℝ)⁻¹ * ∑ l ∈ S.erase i, ‖ξ l - v‖ := by
            gcongr; exact norm_sum_le _ _
  have hS_step : ∑ i ∈ S, ‖ξ i‖ ≤ (((m : ℝ) + (h : ℝ) - 2) / (m : ℝ)) * ∑ i ∈ S, ‖ξ i - v‖ := by
    have hsum1 := Finset.sum_le_sum hxi_bd
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have hdouble : ∑ i ∈ S, ∑ l ∈ S.erase i, ‖ξ l - v‖ = ((h : ℝ) - 1) * ∑ l ∈ S, ‖ξ l - v‖ := by
      have hrewrite : ∀ i ∈ S, ∑ l ∈ S.erase i, ‖ξ l - v‖ =
          ∑ l ∈ S, if l ≠ i then ‖ξ l - v‖ else 0 := fun i _ => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext l; simp [Finset.mem_erase, Finset.mem_filter, and_comm])
          fun _ _ => rfl
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
      have hterm : ∀ l ∈ S, (∑ i ∈ S, if l ≠ i then ‖ξ l - v‖ else 0) = ((h : ℝ) - 1) * ‖ξ l - v‖ := by
        intro l hl
        have hf : S.filter (fun i => l ≠ i) = S.erase l := by
          ext i; simp [Finset.mem_erase, and_comm, ne_comm]
        rw [← Finset.sum_filter, hf, Finset.sum_const, Finset.card_erase_of_mem hl, nsmul_eq_mul,
          Nat.cast_sub hs1, Nat.cast_one]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [hdouble] at hsum1
    have hcoeff : (1 - (m : ℝ)⁻¹) * ∑ i ∈ S, ‖ξ i - v‖ +
          (m : ℝ)⁻¹ * (((h : ℝ) - 1) * ∑ i ∈ S, ‖ξ i - v‖) =
        (((m : ℝ) + (h : ℝ) - 2) / (m : ℝ)) * ∑ i ∈ S, ‖ξ i - v‖ := by
      field_simp [hm_pos.ne']; ring
    linarith
  have hhy : ∑ i ∈ S, ‖ξ i - v‖ ≤ (m : ℝ) * A / ((m : ℝ) - (h : ℝ)) :=
    (le_div_iff₀ hmh_pos).mpr (by linarith)
  have hm_h2_nn : 0 ≤ ((m : ℝ) + (h : ℝ) - 2) / (m : ℝ) := by
    have : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hs1
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    exact div_nonneg (by linarith) hm_pos.le
  calc ∑ i ∈ S, ‖ξ i‖ ≤ (((m : ℝ) + (h : ℝ) - 2) / (m : ℝ)) * ((m : ℝ) * A / ((m : ℝ) - (h : ℝ))) :=
        hS_step.trans (mul_le_mul_of_nonneg_left hhy hm_h2_nn)
    _ = A + 2 * A * ((h : ℝ) - 1) / ((m : ℝ) - (h : ℝ)) := by
        field_simp [hm_pos.ne', hmh_pos.ne']; ring

private lemma convex_piecewise_pow_bound {y D A : ℝ} (hD0 : 0 ≤ D) (hDA : D < A)
    (hy0 : 0 ≤ y) (hyA : y ≤ A) (q : ℕ) (hq : 1 ≤ q) :
    y ^ q ≤ D ^ (q - 1) * y + ((A ^ q - A * D ^ (q - 1)) / (A - D)) * max (y - D) 0 := by
  rcases le_or_gt y D with hyD | hyD
  · rw [max_eq_right (sub_nonpos.mpr hyD), mul_zero, add_zero]
    have hq1 : y ^ q = y ^ (q - 1) * y := by
      rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hq]
    rw [hq1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hyD (q - 1)) hy0
  · rw [max_eq_left (sub_pos.mpr hyD).le]
    let θ : ℝ := (y - D) / (A - D)
    have hAD : 0 < A - D := sub_pos.mpr hDA
    have hθ0 : 0 ≤ θ := div_nonneg (sub_pos.mpr hyD).le hAD.le
    have hθ1 : θ ≤ 1 := (div_le_one hAD).mpr (by linarith)
    have hy_eq : (1 - θ) * D + θ * A = y := by
      dsimp [θ]; field_simp [hAD.ne']; ring
    have hconv := (convexOn_pow q).2 (show D ∈ Set.Ici (0 : ℝ) from hD0)
      (show A ∈ Set.Ici (0 : ℝ) from hD0.trans hDA.le) (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
    simp only [smul_eq_mul, hy_eq] at hconv
    have hid : (1 - θ) * D ^ q + θ * A ^ q =
        D ^ (q - 1) * y + ((A ^ q - A * D ^ (q - 1)) / (A - D)) * (y - D) := by
      have hDq : D ^ q = D * D ^ (q - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq]
      dsimp [θ]; rw [hDq]; field_simp [hAD.ne']; ring
    linarith

end Lemma7_2_And_7_3

end Erdos114H3H2Proof

open scoped ENNReal in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.H2 := by
  intro m hm ξ hzero hfin
  let E_enn : ℝ≥0∞ := (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)
  have hpart1 : ∀ i : Fin m, (913 / 500 : ℝ) * ‖ξ i‖ ≤ E_enn.toReal := fun i => by
    have h1 := Erdos114H3H2Proof.single_root_energy_le (by omega) ξ hzero i
    have hto := ENNReal.toReal_mono hfin.ne h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  refine ⟨hpart1, fun A hA hEA => ?_⟩
  have hE_le : E_enn ≤ ENNReal.ofReal ((913 / 500 : ℝ) * A) := by
    calc E_enn = ENNReal.ofReal E_enn.toReal := (ENNReal.ofReal_toReal hfin.ne).symm
      _ ≤ ENNReal.ofReal ((913 / 500 : ℝ) * A) := ENNReal.ofReal_le_ofReal hEA
  have hl1_enn := Erdos114H3H2Proof.weighted_sqrt3_energy_le ξ m (fun _ => 1)
    (by simp [Fintype.card_fin]) (fun _ => zero_le_one)
    (by simpa using hzero)
  have hl1_le : (Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, ‖ξ j‖ ≤
      (913 / 500 : ℝ) * A := by
    have h1 : ENNReal.ofReal ((Real.sqrt 3 / 2 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, ‖ξ j‖) ≤
        ENNReal.ofReal ((913 / 500 : ℝ) * A) := by
      calc _ ≤ Erdos114H3H2Proof.EWeighted ξ (fun _ => 1) := by simpa using hl1_enn
        _ = E_enn := by simp only [Erdos114H3H2Proof.EWeighted, Erdos114H3H2Proof.fWeighted,
            one_mul, Complex.ofReal_one, E_enn]
        _ ≤ ENNReal.ofReal ((913 / 500 : ℝ) * A) := hE_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hsqrt3_gt : (433 / 250 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hS_bd : ∑ j : Fin m, ‖ξ j‖ ≤ 1000 * A / 433 := by
    have hS0 : 0 ≤ ∑ j : Fin m, ‖ξ j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hc_le : (433 / 500 : ℝ) * (913 / 1000 : ℝ) * ∑ j : Fin m, ‖ξ j‖ ≤ (913 / 500 : ℝ) * A := by
      have h1 : (433 / 500 : ℝ) ≤ Real.sqrt 3 / 2 := by linarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num)) hS0).trans hl1_le
    linarith
  refine ⟨hS_bd, fun q hq => ?_⟩
  let S : ℝ := 1000 * A / 433
  let D : ℝ := (S + A) / ((m : ℝ) - 1)
  have hm5R : (5 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hD0 : 0 ≤ D := div_nonneg (by dsimp [S]; positivity) (by linarith)
  have hDA : D < A := by
    dsimp [D, S]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hb1 : ∀ i : Fin m, ‖ξ i‖ ≤ A := fun i => by
    have := (hpart1 i).trans hEA
    linarith
  let T : Finset (Fin m) := Finset.univ.filter (fun i => D < ‖ξ i‖)
  have hT_ex : ∑ i : Fin m, max (‖ξ i‖ - D) 0 ≤ A - D := by
    have hfilt : ∑ i : Fin m, max (‖ξ i‖ - D) 0 = ∑ i ∈ T, (‖ξ i‖ - D) := by
      have hif : ∀ i : Fin m, max (‖ξ i‖ - D) 0 = if D < ‖ξ i‖ then (‖ξ i‖ - D) else 0 := fun i => by
        by_cases hi : D < ‖ξ i‖
        · simp [hi, max_eq_left (sub_pos.mpr hi).le]
        · simp [hi, max_eq_right (sub_nonpos.mpr (not_lt.mp hi))]
      simp_rw [hif]; exact (Finset.sum_filter (fun i => D < ‖ξ i‖) (fun i => ‖ξ i‖ - D)).symm
    rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos T.card with h0 | hpos
    · have hTe : T = ∅ := Finset.card_eq_zero.mp h0
      simp [hTe]; linarith
    · have hltm : T.card < m := by
        by_contra hge
        have hTm : T = Finset.univ := Finset.eq_univ_of_card T
          (le_antisymm (Finset.card_le_univ T) (by simpa [Fintype.card_fin] using not_lt.mp hge))
        have hlow : (m : ℝ) * D < ∑ i ∈ T, ‖ξ i‖ := by
          calc (m : ℝ) * D = ∑ _i ∈ T, D := by simp [hTm, Finset.sum_const, nsmul_eq_mul]
            _ < ∑ i ∈ T, ‖ξ i‖ := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, by rw [hTm]; exact Finset.mem_univ _⟩
                fun i hi => (Finset.mem_filter.mp hi).2
        have hsum_T_le : ∑ i ∈ T, ‖ξ i‖ ≤ S := by rw [hTm]; exact hS_bd
        have hSmD : S < (m : ℝ) * D := by
          dsimp [D, S]
          rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]
          nlinarith
        linarith
      by_cases hSA : S ≤ A + ((T.card : ℝ) - 1) * D
      · have hsum_T_le : ∑ i ∈ T, ‖ξ i‖ ≤ S :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => norm_nonneg _).trans hS_bd
        linarith
      · have hsub_bd := Erdos114H3H2Proof.subset_energy_sum_le ξ hzero A hA hE_le T hpos hltm
        have hmh : 0 < (m : ℝ) - (T.card : ℝ) := by
          have : (T.card : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hltm; linarith
        have hS_lt : A + ((T.card : ℝ) - 1) * D < S := lt_of_not_ge hSA
        have hmhD : 2 * A < D * ((m : ℝ) - (T.card : ℝ)) := by
          have hm1D : S + A = ((m : ℝ) - 1) * D := by dsimp [D]; field_simp [(by linarith : (m : ℝ) - 1 ≠ 0)]
          nlinarith
        have hfrac : 2 * A / ((m : ℝ) - (T.card : ℝ)) < D := (div_lt_iff₀ hmh).mpr hmhD
        have hT1 : 0 ≤ (T.card : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (T.card : ℝ) := Nat.one_le_cast.mpr hpos; linarith
        have hh : 2 * A * ((T.card : ℝ) - 1) / ((m : ℝ) - (T.card : ℝ)) ≤ ((T.card : ℝ) - 1) * D := by
          rw [mul_div_right_comm]
          calc (2 * A / ((m : ℝ) - (T.card : ℝ))) * ((T.card : ℝ) - 1)
              ≤ D * ((T.card : ℝ) - 1) := mul_le_mul_of_nonneg_right hfrac.le hT1
            _ = ((T.card : ℝ) - 1) * D := mul_comm _ _
        linarith
  have hslope_nn : 0 ≤ (A ^ q - A * D ^ (q - 1)) / (A - D) := by
    have hpow : A * D ^ (q - 1) ≤ A ^ q := by
      have : A * A ^ (q - 1) = A ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq]
      rw [← this]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hDA.le (q - 1)) hA.le
    exact div_nonneg (sub_nonneg.mpr hpow) (sub_pos.mpr hDA).le
  calc ∑ i : Fin m, ‖ξ i‖ ^ q
      ≤ ∑ i : Fin m, (D ^ (q - 1) * ‖ξ i‖ +
          ((A ^ q - A * D ^ (q - 1)) / (A - D)) * max (‖ξ i‖ - D) 0) :=
        Finset.sum_le_sum fun i _ =>
          Erdos114H3H2Proof.convex_piecewise_pow_bound hD0 hDA (norm_nonneg _) (hb1 i) q hq
    _ = D ^ (q - 1) * ∑ i : Fin m, ‖ξ i‖ +
          ((A ^ q - A * D ^ (q - 1)) / (A - D)) * ∑ i : Fin m, max (‖ξ i‖ - D) 0 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ D ^ (q - 1) * S + ((A ^ q - A * D ^ (q - 1)) / (A - D)) * (A - D) := by
        gcongr
    _ = A ^ q + (S - A) * D ^ (q - 1) := by
        have hAD : A - D ≠ 0 := (sub_pos.mpr hDA).ne'
        field_simp [hAD]; ring
