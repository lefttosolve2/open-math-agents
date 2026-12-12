import OMAStatements.S_mo_248211
import Mathlib

-- Problem: Improved Hardy Inequality when orthogonal to radial functions?
-- Credit: @Halldon
/-!
# The order-one Hardy inequality with zero spherical means

The multiplier is literally the norm of frequency times 2π, including at
p = 1. Use a difference of two Gaussian kernels before passing to the
Riesz potential, subtracting the value at the larger radius. The sign of
the difference is independent of the scale. We integrate it absolutely,
then use the zero spherical mean to eliminate the radial remainder.

For p = ∞, inductively stack dilates of a smooth compactly supported
odd function. Its order-one derivative vanishes at the origin and tends
to zero at infinity. Increasing the separation makes the extra cost in
the supremum arbitrarily small, while the slope at zero grows by one.

Thanks to @Eloitor for the statement and endpoint ideas in the
LeftToSolve note 2392487 on mo-248211.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal FourierTransform
open OMA.S_mo_248211

namespace Angular

variable {d : ℕ}

noncomputable def radial (d : ℕ) (r : ℝ) : ℝ := 1 / r ^ (d - 1)

noncomputable def ker (x y : Space d) : ℝ :=
  |radial d ‖x-y‖ - radial d (max ‖x‖ ‖y‖)| / ‖x‖

noncomputable def majorant (f : Space d → ℂ) (x : Space d) : ℝ :=
  ∫ y, ker x y * ‖f y‖

end Angular

/-!
We estimate the Riesz potential of order one modulo an arbitrary radial
error. Subtracting the kernel at the larger radius makes the integral
operator absolutely bounded for *every finite* exponent, even one.
The discarded part is eliminated by comparing two points on the same
sphere and then taking the spherical mean.
-/
namespace Angular.Absolutely

open Set Real
open scoped RealInnerProductSpace
variable {d : ℕ}

private noncomputable def gau (t r : ℝ) : ℝ := rexp (-π * (t * r)^2)
private noncomputable def physical (d : ℕ) (t r : ℝ) : ℝ :=
  t ^ (d - 2) * gau t r
private noncomputable def spectral (t r : ℝ) : ℝ :=
  t⁻¹ ^ 2 * (2 * π * r) * gau t⁻¹ r

private noncomputable def cPhys (d : ℕ) : ℝ :=
  ∫ t in Ioi (0:ℝ), physical d t 1
private noncomputable def cSpec : ℝ :=
  2 * π * ∫ t in Ioi (0:ℝ), gau t 1

private theorem spec_pos : 0 < cSpec := by
  unfold cSpec gau
  simp only [mul_one, integral_gaussian_Ioi]
  positivity

private theorem spectral_int {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), spectral t r) = cSpec := by
  let g : ℝ → ℝ := fun w => (2*π*r) * gau w r
  calc
    _ = ∫ w in Ioi (0:ℝ), g w := by
      rw [← integral_comp_rpow_Ioi g (by norm_num : (-1:ℝ) ≠ 0)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [show (-1:ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg (mem_Ioi.mp ht).le, Real.rpow_two]
      simp only [abs_neg, abs_one, one_mul, Real.rpow_neg_one, 
        smul_eq_mul, spectral, g, inv_pow]
      ring
    _ = _ := by
      have h := integral_comp_mul_right_Ioi (fun t => gau t 1) 0 hr
      simp only [smul_eq_mul, zero_mul, gau, mul_one] at h
      unfold g gau
      rw [MeasureTheory.integral_const_mul, h]
      unfold cSpec gau
      simp only [mul_one]
      field_simp

private theorem spectral_ok {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun t => spectral t r) (Ioi 0) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [spectral]
  · exact Integrable.of_integral_ne_zero (by rw [spectral_int h]; exact spec_pos.ne')

private lemma phys_pos (d : ℕ) : 0 < cPhys d := by
  have hi : IntegrableOn (fun t => physical d t 1) (Ioi 0) := by
    simpa [physical, gau] using integrableOn_rpow_mul_exp_neg_mul_sq pi_pos
      (show (-1:ℝ) < ↑(d-2) by linarith [Nat.cast_nonneg (α := ℝ) (d-2)])
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).2
  · have he : Function.support (fun t => physical d t 1) ∩ Ioi 0 = Ioi 0 := by
      refine inter_eq_self_of_subset_right fun t ht => ?_
      have ht' : (0:ℝ) < t := ht
      change physical d t 1 ≠ 0
      unfold physical gau
      positivity
    rw [he]
    exact isOpen_Ioi.measure_pos volume nonempty_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 ≤ physical d t 1
    have ht' : (0:ℝ) < t := ht
    unfold physical gau
    positivity

private lemma phys_int (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), physical d t r) = cPhys d * radial d r := by
  have h := integral_comp_mul_right_Ioi (fun t => physical d t 1) 0 hr
  rw [zero_mul, smul_eq_mul] at h
  calc
    _ = (r ^ (d - 2))⁻¹ * ∫ t in Ioi (0:ℝ), physical d (t*r) 1 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      simp only [physical, gau, mul_one, mul_pow]
      field_simp
    _ = _ := by
      rw [h, radial, show d-1=d-2+1 by omega, pow_succ]
      unfold cPhys
      field_simp

private lemma phys_ok (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => physical d t r) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [phys_int hd hr]
  exact mul_ne_zero (phys_pos d).ne' (one_div_ne_zero (by positivity))

/- Fourier calculation. We keep the normalization constant implicit. -/
private noncomputable def mult (u : SchwartzMap (Space d) ℂ) (ξ : Space d) : ℂ :=
  (2 * π * ‖ξ‖) • (𝓕 u) ξ

private lemma mult_ok (u : SchwartzMap (Space d) ℂ) : Integrable (mult u) := by
  have c : Continuous (mult u) :=
    ((continuous_const.mul continuous_norm).smul (𝓕 u).continuous)
  apply Integrable.mono' (((𝓕 u).integrable_pow_mul volume 1).const_mul (2 * π))
    c.aestronglyMeasurable
  filter_upwards with ξ
  rw [mult, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp [mul_assoc]

private lemma nabla_eq (u : SchwartzMap (Space d) ℂ) :
    absNabla u = 𝓕⁻ (mult u) := by
  unfold absNabla mult
  rw [SchwartzMap.fourier_coe]

theorem continuous_nabla (u : SchwartzMap (Space d) ℂ) : Continuous (absNabla u) := by
  rw [nabla_eq]
  have hc : Continuous fun p : Space d × Space d => (-innerₗ (Space d)) p.1 p.2 :=
    continuous_inner.neg
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hc (mult_ok u)

private noncomputable def shifted (x : Space d) (u : SchwartzMap (Space d) ℂ)
    (ξ : Space d) : ℂ := 𝐞 ⟪ξ,x⟫ • (𝓕 u) ξ

private lemma shifted_int (x : Space d) (u : SchwartzMap (Space d) ℂ) :
    Integrable (shifted x u) := by
  have hc : Continuous fun p : Space d × Space d => (-innerₗ (Space d)) p.1 p.2 :=
    continuous_inner.neg
  simpa using! (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
    hc x).2 (show Integrable (fun ξ => (𝓕 u) ξ) from (𝓕 u).integrable)

private lemma shifted_eq (x : Space d) (u : SchwartzMap (Space d) ℂ) :
    (∫ ξ, shifted x u ξ) = u x := by
  have hf : Integrable (𝓕 (u : Space d → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 u).integrable
  simpa only [Real.fourierInv_eq, ← SchwartzMap.fourier_coe, shifted] using
    (show Integrable (⇑u) from u.integrable).fourierInv_fourier_eq hf u.continuous.continuousAt (v := x)

private lemma off_point (hd : 3 ≤ d) (x : Space d) : ∀ᵐ y ∂volume, y ≠ x := by
  let _ : NeZero d := ⟨by omega⟩
  rw [ae_iff]
  simp

private lemma spectral_fubini (hd : 3 ≤ d) (x : Space d) (u : SchwartzMap (Space d) ℂ) :
    IntegrableOn (fun t => ∫ ξ, spectral t ‖ξ‖ • shifted x u ξ) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), ∫ ξ, spectral t ‖ξ‖ • shifted x u ξ) = cSpec • u x := by
  have hc : Continuous (shifted x u) :=
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      (𝓕 u).continuous
  have hh : Integrable (Function.uncurry fun t ξ => spectral t ‖ξ‖ • shifted x u ξ)
      ((volume.restrict (Ioi 0)).prod volume) := by
    apply (integrable_prod_iff' ?_).mpr
    · constructor
      · exact Eventually.of_forall fun ξ =>
          (spectral_ok (norm_nonneg ξ)).smul_const (shifted x u ξ)
      · apply ((shifted_int x u).norm.const_mul cSpec).congr
        filter_upwards [off_point hd (0:Space d)] with ξ hξ
        change cSpec * ‖shifted x u ξ‖ =
          ∫ t in Ioi (0:ℝ), ‖spectral t ‖ξ‖ • shifted x u ξ‖
        rw [← spectral_int (norm_pos_iff.mpr hξ), ← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with t
        rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ spectral t ‖ξ‖ by
          unfold spectral gau; positivity)]
    · unfold Function.uncurry spectral gau
      fun_prop
  refine ⟨hh.integral_prod_left, ?_⟩
  rw [integral_integral_swap hh, ← shifted_eq x u, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [off_point hd (0:Space d)] with ξ hξ
  rw [integral_smul_const, spectral_int (norm_pos_iff.mpr hξ)]

private noncomputable def wave (x : Space d) (u : SchwartzMap (Space d) ℂ)
    (ξ : Space d) : ℂ := 𝐞 ⟪ξ,x⟫ • mult u ξ

private lemma wave_ok (x : Space d) (u : SchwartzMap (Space d) ℂ) :
    Integrable (wave x u) := by
  have hc : Continuous fun p : Space d × Space d => (-innerₗ (Space d)) p.1 p.2 :=
    continuous_inner.neg
  simpa using! (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
    hc x).2 (mult_ok u)

private lemma wave_ft (x w : Space d) (u : SchwartzMap (Space d) ℂ) :
    𝓕 (wave x u) w = absNabla u (x - w) := by
  rw [nabla_eq, Real.fourierInv_eq, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [wave, smul_smul, mul_comm, inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul]

private noncomputable def bell (d : ℕ) (t : ℝ) (w : Space d) : ℂ := ↑(gau t ‖w‖)

private lemma bell_eq (t : ℝ) (w : Space d) :
    bell d t w = Complex.exp (-(↑(π*t^2) : ℂ) * (‖w‖ : ℂ)^2) := by
  simp only [bell, gau, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg]
  ring_nf

private lemma bell_ok (d : ℕ) {t : ℝ} (ht : 0 < t) : Integrable (bell d t) := by
  simp_rw [show bell d t = fun w : Space d =>
      Complex.exp (-(↑(π*t^2) : ℂ) * (‖w‖ : ℂ)^2) from funext (bell_eq t)]
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (↑(π*t^2) : ℂ).re by rw [Complex.ofReal_re]; positivity) 0 (0 : Space d)

private lemma bell_ft {t : ℝ} (ht : 0 < t) (ξ : Space d) :
    𝓕 (bell d t) ξ = ↑((t⁻¹)^d * gau t⁻¹ ‖ξ‖) := by
  rw [show bell d t = fun w : Space d =>
      Complex.exp (-(↑(π*t^2) : ℂ) * (‖w‖ : ℂ)^2) from funext (bell_eq t)]
  rw [fourier_gaussian_innerProductSpace
    (show 0 < (↑(π*t^2) : ℂ).re by rw [Complex.ofReal_re]; positivity)]
  conv_rhs => rw [Complex.ofReal_mul, gau, Complex.ofReal_exp]
  congr 1
  · rw [finrank_euclideanSpace_fin,
      show (π : ℂ) / (↑(π*t^2) : ℂ) = ↑((t⁻¹) ^ (2:ℝ)) by
        simp only [Real.rpow_two, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_mul]
        have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
        have hp' : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
        field_simp]
    rw [← Complex.cpow_mul_ofReal_nonneg (by positivity : 0 ≤ t⁻¹) 2]
    rw [Complex.ofReal_ofNat, show (2:ℂ) * (d / 2 : ℂ) = ↑d by ring,
      Complex.cpow_natCast, Complex.ofReal_pow]
  · congr 1
    push_cast
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hp' : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    field_simp

private lemma convolution (hd : 3 ≤ d) (u : SchwartzMap (Space d) ℂ)
    (x : Space d) {t : ℝ} (ht : 0 < t) :
    (∫ ξ, spectral t ‖ξ‖ • shifted x u ξ) =
      ∫ y, physical d t ‖x-y‖ • absNabla u y := by
  have he : (∫ ξ, 𝓕 (bell d t) ξ • wave x u ξ) =
      ∫ w, bell d t w • 𝓕 (wave x u) w := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ (Space d)) Real.continuous_fourierChar continuous_inner
      (bell_ok d ht) (wave_ok x u))
  apply Eq.trans _ (Eq.trans (congrArg (fun a : ℂ => t^(d-2) • a) he) _)
  · rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [bell_ft ht, wave, mult, smul_comm (𝐞 _), ← shifted, Complex.coe_smul, smul_smul,
      smul_smul]
    congr 1
    unfold spectral
    have hk : t^d = t^(d-2) * t^2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [inv_pow, inv_pow, hk]
    field_simp
  · rw [← integral_smul, ← integral_sub_left_eq_self
        (fun y => physical d t ‖x-y‖ • absNabla u y) volume x]
    apply integral_congr_ae
    filter_upwards with w
    rw [wave_ft, sub_sub_cancel, bell, Complex.coe_smul, smul_smul, physical]

private lemma phys_nonneg (d : ℕ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    0 ≤ physical d t r := by unfold physical gau; positivity

private lemma phys_anti (d : ℕ) {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) :
    physical d t b ≤ physical d t a := by
  unfold physical gau
  rw [neg_mul, neg_mul]
  gcongr

private lemma phys_space {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : Space d => physical d t ‖y‖) := by
  have h := (bell_ok d ht).norm.const_mul (t ^ (d - 2))
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [physical, bell, Complex.norm_real, Real.norm_eq_abs, gau, abs_of_pos (Real.exp_pos _)]

private lemma nabla_bound (u : SchwartzMap (Space d) ℂ) (x : Space d) :
    ‖absNabla u x‖ ≤ ∫ ξ, ‖mult u ξ‖ := by
  rw [nabla_eq, Real.fourierInv_eq]
  apply (norm_integral_le_integral_norm _).trans
  simp only [Circle.norm_smul, le_refl]

private lemma gaussian_space (x : Space d) (u : SchwartzMap (Space d) ℂ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun y => physical d t ‖x-y‖ • absNabla u y) ∧
    Integrable (fun y => physical d t (max ‖x‖ ‖y‖) • absNabla u y) := by
  have hb : ∀ᵐ y ∂volume, ‖absNabla u y‖ ≤ ∫ ξ, ‖mult u ξ‖ :=
    Eventually.of_forall (nabla_bound u)
  have h0 : Integrable (fun y : Space d => physical d t (max ‖x‖ ‖y‖)) := by
    apply (phys_space ht).mono'
    · unfold physical gau
      fun_prop
    · filter_upwards with y
      rw [Real.norm_of_nonneg (phys_nonneg d ht _)]
      exact phys_anti d ht (norm_nonneg _) (le_max_right _ _)
  exact ⟨((phys_space ht).comp_sub_left x).smul_bdd _
    (continuous_nabla u).aestronglyMeasurable hb, h0.smul_bdd _
    (continuous_nabla u).aestronglyMeasurable hb⟩

/- The pointwise sign of the Gaussian difference does not depend on scale.
Consequently we get the *exact* absolute integral of this difference. -/
private lemma phys_abs (hd : 3 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi (0:ℝ), |physical d t a - physical d t b|) =
      cPhys d * |radial d a - radial d b| := by
  have h : (∫ t in Ioi (0:ℝ), physical d t a - physical d t b) =
      cPhys d * (radial d a - radial d b) := by
    rw [integral_sub (phys_ok hd ha) (phys_ok hd hb), phys_int hd ha,
      phys_int hd hb, mul_sub]
  rw [← abs_of_pos (phys_pos d), ← abs_mul, ← h]
  rcases le_total a b with hab|hba
  · have hp : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun t =>
        physical d t a - physical d t b := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact sub_nonneg.mpr (phys_anti d ht ha.le hab)
    rw [abs_of_nonneg (integral_nonneg_of_ae hp)]
    apply integral_congr_ae
    filter_upwards [hp] with t ht using abs_of_nonneg ht
  · have hp : (fun t => physical d t a - physical d t b) ≤ᵐ[volume.restrict (Ioi (0:ℝ))]
        0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact sub_nonpos.mpr (phys_anti d ht hb.le hba)
    rw [abs_of_nonpos (integral_nonpos_of_ae hp), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hp] with t ht using abs_of_nonpos ht

private noncomputable def deltaG (x : Space d) (u : SchwartzMap (Space d) ℂ)
    (t : ℝ) (y : Space d) : ℂ :=
  (physical d t ‖x-y‖ - physical d t (max ‖x‖ ‖y‖)) • absNabla u y

private lemma delta_int (hd : 3 ≤ d) (x : Space d) (hx : x ≠ 0)
    (u : SchwartzMap (Space d) ℂ) (y : Space d) (hy : y ≠ x) :
    (∫ t in Ioi (0:ℝ), ‖deltaG x u t y‖) =
      (cPhys d * ‖x‖) * (ker x y * ‖absNabla u y‖) := by
  have ha : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
  have hx' := norm_pos_iff.mpr hx
  have hb : 0 < max ‖x‖ ‖y‖ := hx'.trans_le (le_max_left _ _)
  simp only [deltaG, norm_smul, Real.norm_eq_abs]
  rw [integral_mul_const, phys_abs hd ha hb, ker]
  field_simp

private lemma delta_ok (hd : 3 ≤ d) (x : Space d) (hx : x ≠ 0)
    (u : SchwartzMap (Space d) ℂ)
    (hu : Integrable (fun y => ker x y * ‖absNabla u y‖)) :
    Integrable (Function.uncurry (deltaG x u))
      ((volume.restrict (Ioi 0)).prod volume) := by
  apply (integrable_prod_iff' ?_).mpr
  · constructor
    · filter_upwards [off_point hd x] with y hy
      have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
      have hb : 0 < max ‖x‖ ‖y‖ :=
        (norm_pos_iff.mpr hx).trans_le (le_max_left _ _)
      exact ((phys_ok hd ha).sub (phys_ok hd hb)).smul_const (absNabla u y)
    · apply (hu.const_mul (cPhys d * ‖x‖)).congr
      filter_upwards [off_point hd x] with y hy using (delta_int hd x hx u y hy).symm
  · have hc := continuous_nabla u
    unfold Function.uncurry deltaG physical gau
    fun_prop

private lemma delta_norm (hd : 3 ≤ d) (x : Space d) (hx : x ≠ 0)
    (u : SchwartzMap (Space d) ℂ)
    (hu : Integrable (fun y => ker x y * ‖absNabla u y‖)) :
    ‖∫ t in Ioi (0:ℝ), ∫ y, deltaG x u t y‖ ≤
      (cPhys d * ‖x‖) * majorant (absNabla u) x := by
  rw [integral_integral_swap (delta_ok hd x hx u hu), majorant, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hu.const_mul _)
  filter_upwards [off_point hd x] with y hy
  exact (norm_integral_le_integral_norm _).trans (delta_int hd x hx u y hy).le

private noncomputable def remainder (u : SchwartzMap (Space d) ℂ) (r : ℝ) : ℂ :=
  ∫ t in Ioi (0:ℝ), ∫ y, physical d t (max r ‖y‖) • absNabla u y

private lemma representation (hd : 3 ≤ d) (x : Space d) (hx : x ≠ 0)
    (u : SchwartzMap (Space d) ℂ)
    (hu : Integrable (fun y => ker x y * ‖absNabla u y‖)) :
    ‖cSpec • u x - remainder u ‖x‖‖ ≤
      (cPhys d * ‖x‖) * majorant (absNabla u) x := by
  have he : remainder u ‖x‖ =
      cSpec • u x - ∫ t in Ioi (0:ℝ), ∫ y, deltaG x u t y := by
    obtain ⟨h₁,h₂⟩ := spectral_fubini hd x u
    have h₃ : IntegrableOn (fun t => ∫ y, deltaG x u t y) (Ioi 0) :=
      (delta_ok hd x hx u hu).integral_prod_left
    rw [← h₂, ← integral_sub h₁ h₃]
    unfold remainder
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    change (∫ y, physical d t (max ‖x‖ ‖y‖) • absNabla u y) =
      (∫ ξ, spectral t ‖ξ‖ • shifted x u ξ) - ∫ y, deltaG x u t y
    obtain ⟨ha,hb⟩ := gaussian_space x u ht
    simp only [convolution hd u x ht, deltaG, sub_smul, integral_sub ha hb, sub_sub_cancel]
  rw [he, sub_sub_cancel]
  exact delta_norm hd x hx u hu

private noncomputable def factor (d : ℕ) : ℝ≥0 :=
  ⟨cPhys d / cSpec, (div_pos (phys_pos _) spec_pos).le⟩

private lemma oscillation (hd : 3 ≤ d) (x z : Space d) (hx : x ≠ 0)
    (h : ‖x‖ = ‖z‖) (u : SchwartzMap (Space d) ℂ)
    (hu : Integrable (fun y => ker x y * ‖absNabla u y‖))
    (hv : Integrable (fun y => ker z y * ‖absNabla u y‖)) :
    ‖u x - u z‖ / ‖x‖ ≤
      (factor d : ℝ) * majorant (absNabla u) x + (factor d : ℝ) * majorant (absNabla u) z := by
  have hx' := norm_pos_iff.mpr hx
  have hz := norm_pos_iff.mp (h ▸ hx' : 0 < ‖z‖)
  have hb := representation hd z hz u hv
  rw [← h] at hb
  have ha := (norm_sub_le (cSpec • u x - remainder u ‖x‖)
    (cSpec • u z - remainder u ‖x‖)).trans
    (add_le_add (representation hd x hx u hu) hb)
  rw [sub_sub_sub_cancel_right, ← smul_sub, norm_smul, Real.norm_of_nonneg spec_pos.le] at ha
  change _ ≤ cPhys d / cSpec * _ + cPhys d / cSpec * _
  have hp := spec_pos
  field_simp
  linarith

end Angular.Absolutely

/-! ## Weighted estimates for the absolute kernel -/

namespace Angular.Schur

open Angular

variable {d : ℕ}

private theorem ker_nn (x y : Space d) : 0 ≤ ker x y := by
  unfold ker
  positivity

private theorem radial_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ radial d r := by
  unfold radial
  positivity

/-- The weighted row. The two exponents in the proof add up to two. -/
private noncomputable def L (t : ℝ) (x y : Space d) :=
  ker x y * (‖x‖ / ‖y‖) ^ t

private theorem L_nn (t : ℝ) (x y : Space d) : 0 ≤ L t x y :=
  mul_nonneg (ker_nn ..) (Real.rpow_nonneg (by positivity) _)

private theorem L_left_meas (t : ℝ) (x : Space d) :
    Measurable (L t x) := by
  unfold L ker radial
  fun_prop

private theorem L_smul (dpos : 0 < d) (t : ℝ) (x y : Space d) {a : ℝ} (ha : 0 < a) :
    L t (a • x) (a • y) = (a^d)⁻¹ * L t x y := by
  unfold L ker radial
  rw [← smul_sub, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
    ← mul_max_of_nonneg _ _ ha.le, mul_div_mul_left _ _ ha.ne',
    mul_pow, mul_pow, one_div, one_div, mul_inv, mul_inv, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < (a^(d-1))⁻¹)]
  rw [show a^d = a^(d-1) * a by rw [← pow_succ, Nat.sub_add_cancel dpos]]
  simp only [div_eq_mul_inv, mul_inv]
  ring_nf

private noncomputable def tailC (d : ℕ) : ℝ := 2 * (d-1 : ℕ) * 2 ^ (d-1-1)

private theorem far_radial (hd : 3 ≤ d) (a b : ℝ) (hb : 2 ≤ b) (hab : |a-b| ≤ 1) :
    |radial d a - radial d b| ≤ tailC d / b^d := by
  have hb' : 0 < b := by linarith
  have ha' : 0 < a := by linarith [(abs_le.mp hab).1]
  have h1 : |a⁻¹-b⁻¹| ≤ 2 / b^2 := by
    rw [show a⁻¹-b⁻¹ = (b-a)/(a*b) by field_simp, abs_div, abs_of_pos (mul_pos ha' hb'),
      abs_sub_comm]
    apply (div_le_div_of_nonneg_right hab (by positivity)).trans
    field_simp
    linarith [(abs_le.mp hab).1]
  have h2 : max |a⁻¹| |b⁻¹| ≤ 2 / b := by
    rw [abs_of_pos (by positivity : 0 < a⁻¹), abs_of_pos (by positivity : 0 < b⁻¹)]
    apply max_le <;> field_simp <;> linarith [(abs_le.mp hab).1]
  unfold radial tailC
  simp only [one_div, ← inv_pow]
  refine (abs_pow_sub_pow_le a⁻¹ b⁻¹ (d-1)).trans ?_
  calc
    _ ≤ 2 / b^2 * ((d-1 : ℕ) : ℝ) * (2 / b)^(d-1-1) := by
      gcongr
    _ = _ := by
      rw [show b^d = b^(d-1-1) * b^2 by rw [← pow_add]; congr; omega, div_pow]
      ring_nf

private theorem L_unit (t : ℝ) {x : Space d} (hx : ‖x‖ = 1) (y : Space d) :
    L t x y = |radial d ‖x-y‖ - radial d (max 1 ‖y‖)| * ‖y‖ ^ (-t) := by
  simp [L, ker, hx, Real.rpow_neg (norm_nonneg y), Real.inv_rpow (norm_nonneg y)]

private theorem far (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t)
    {x y : Space d} (hx : ‖x‖ = 1) (hy : 2 ≤ ‖y‖) :
    L t x y ≤ tailC d * (2 : ℝ)^((d:ℝ)+t) * (1 + ‖y‖)^(-((d:ℝ)+t)) := by
  have ha : 0 < ‖y‖ := by linarith
  have hh : |‖x-y‖ - ‖y‖| ≤ 1 := by
    rw [norm_sub_rev]
    convert abs_norm_sub_norm_le (y-x) y using 1
    simp [hx]
  rw [L_unit t hx, max_eq_right (by linarith : 1 ≤ ‖y‖)]
  calc
    _ ≤ tailC d / ‖y‖^d * ‖y‖ ^ (-t) := mul_le_mul_of_nonneg_right
      (far_radial hd _ _ hy hh) (by positivity)
    _ = tailC d * (‖y‖⁻¹) ^ ((d : ℝ)+t) := by
      rw [Real.inv_rpow ha.le, Real.rpow_add ha, Real.rpow_natCast, Real.rpow_neg ha.le,
        mul_inv, div_eq_mul_inv, mul_assoc]
    _ ≤ tailC d * (2 * (1 + ‖y‖)⁻¹) ^ ((d:ℝ)+t) := by
      have htC : 0 ≤ tailC d := by unfold tailC; positivity
      gcongr
      field_simp
      linarith
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity), mul_assoc]

private theorem near {t : ℝ} (ht : 0 < t) {x y : Space d}
    (hx : ‖x‖ = 1) :
    L t x y ≤ (2^(d-1)+1 : ℝ) * ‖y‖^(-t) + (2 : ℝ)^t * radial d ‖x-y‖ := by
  rw [L_unit t hx]
  have hu := radial_nn (d:=d) ‖x-y‖ (by positivity)
  have hv := radial_nn (d:=d) (max 1 ‖y‖) (by positivity)
  have hv' : radial d (max 1 ‖y‖) ≤ 1 := by
    unfold radial
    exact div_le_self (by norm_num) (one_le_pow₀ (le_max_left ..))
  have h := abs_sub _ _ |>.trans (le_of_eq
    (congrArg₂ (·+·) (abs_of_nonneg hu) (abs_of_nonneg hv)))
  refine (mul_le_mul_of_nonneg_right (h.trans (add_le_add le_rfl hv'))
    (by positivity : 0 ≤ ‖y‖ ^ (-t))).trans ?_
  by_cases hy : ‖y‖ < (1:ℝ)/2
  · have hw : (1:ℝ)/2 ≤ ‖x-y‖ := by linarith [norm_le_norm_sub_add x y]
    have hw' : radial d ‖x-y‖ ≤ (2:ℝ)^(d-1) := by
      unfold radial
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (by field_simp; linarith) _
    exact (mul_le_mul_of_nonneg_right (add_le_add hw' le_rfl) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · have h2 : ‖y‖ ^ (-t) ≤ (2:ℝ)^t := by
      have hy' : 0 < ‖y‖ := by linarith
      rw [Real.rpow_neg hy'.le, ← Real.inv_rpow hy'.le]
      exact Real.rpow_le_rpow (by positivity) (by field_simp; linarith) ht.le
    rw [add_mul, add_mul, one_mul, mul_comm ((2:ℝ)^t)]
    linarith [mul_le_mul_of_nonneg_left h2 hu,
      show 0 ≤ (2:ℝ)^(d-1) * ‖y‖ ^ (-t) by positivity]

private noncomputable def spot (t : ℝ) (z : Space d) :=
  (Metric.ball (0 : Space d) 3).indicator (fun w => ‖w‖^(-t)) z

private theorem spot_nn (t : ℝ) (z : Space d) : 0 ≤ spot t z := by
  unfold spot Set.indicator
  split_ifs <;> positivity

private theorem spot_eq (t : ℝ) {z : Space d} (hz : ‖z‖ < 3) : spot t z = ‖z‖^(-t) := by
  exact Set.indicator_of_mem (mem_ball_zero_iff.mpr hz) _

private theorem spot_integrable (hd : 3 ≤ d) {t : ℝ} (ht : t < d) :
    Integrable (spot (d:=d) t) := by
  rw [show spot (d:=d) t = (Metric.ball (0 : Space d) 3).indicator
    (fun w => ‖w‖^(-t)) from rfl, integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C:=1) (α:=t) (by simp [Space]; omega) ?_ ?_ ?_
  · simpa [Space] using ht
  · filter_upwards with z
    rw [Real.norm_of_nonneg (by positivity), one_mul]
  · apply Measurable.aestronglyMeasurable
    fun_prop

private theorem L_unit_bound (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) (ht' : t < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space d, ‖x‖ = 1 →
      Integrable (L t x) ∧ (∫ y, L t x y) ≤ C := by
  let F : Space d → ℝ := fun y => (2^(d-1)+1 : ℝ) * spot t y +
    tailC d * (2:ℝ)^((d:ℝ)+t) * (1+‖y‖)^(-((d:ℝ)+t))
  let H : Space d → ℝ := fun y => (2:ℝ)^t * spot ((d-1:ℕ):ℝ) y
  have hf : Integrable F := by
    apply ((spot_integrable hd ht').const_mul _).add
    apply Integrable.const_mul
    apply integrable_one_add_norm
    simp [Space, ht]
  have hh : Integrable H := by
    apply Integrable.const_mul
    apply spot_integrable hd
    exact_mod_cast (show d-1<d by omega)
  refine ⟨max 0 ((∫ y, F y) + ∫ y, H y), le_max_left .., ?_⟩
  intro x hx
  have hi : Integrable (fun y => F y + H (x-y)) := hf.add (hh.comp_sub_left x)
  have hm : ∀ y, ‖L t x y‖ ≤ F y + H (x-y) := by
    intro y
    rw [Real.norm_of_nonneg (L_nn ..)]
    unfold F H
    have h1 := spot_nn t y
    have h2 := spot_nn (((d-1:ℕ):ℝ)) (x-y)
    have h3 : 0 ≤ tailC d := by unfold tailC; positivity
    by_cases hy : ‖y‖ < 2
    · rw [spot_eq t (by linarith : ‖y‖ < 3),
        spot_eq _ (by linarith [norm_sub_le x y] : ‖x-y‖ < 3),
        Real.rpow_neg (norm_nonneg (x-y)), Real.rpow_natCast]
      refine (near ht hx).trans ?_
      unfold radial
      rw [one_div]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
    · exact (far hd ht hx (le_of_not_gt hy)).trans
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  have hL := hi.mono' (L_left_meas t x).aestronglyMeasurable (.of_forall hm)
  refine ⟨hL, (integral_mono hL hi (fun y => (le_abs_self _).trans (hm y))).trans ?_⟩
  rw [integral_add hf (hh.comp_sub_left x), integral_sub_left_eq_self]
  exact le_max_right ..

/-- Scaling reduces a row to two integrable singularities and a decaying tail. -/
private theorem row (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) (ht' : t < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space d,
      Integrable (L t x) ∧ (∫ y, L t x y) ≤ C := by
  obtain ⟨C,hC,h⟩ := L_unit_bound hd ht ht'
  refine ⟨C,hC,?_⟩
  intro x
  by_cases h0 : x = 0
  · rw [h0, show L (d:=d) t 0 = fun _ => 0 by ext; simp [L, ker]]
    simp [hC]
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr h0
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ ha.ne']
  have hx : ‖x‖ • u = x := smul_inv_smul₀ ha.ne' _
  obtain ⟨h1,h2⟩ := h u hu
  have he : (fun y => L t x (‖x‖ • y)) = (fun y => (‖x‖^d)⁻¹ * L t u y) := by
    ext y
    simpa only [hx] using L_smul (by omega : 0 < d) t u y ha
  constructor
  · rw [← integrable_comp_smul_iff volume _ ha.ne', he]
    exact h1.const_mul _
  · have hi := congrArg (fun g : Space d → ℝ => ∫ y, g y) he
    rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR:=ha.le), integral_const_mul,
      finrank_euclideanSpace_fin, smul_eq_mul] at hi
    rw [mul_left_cancel₀ (by positivity : (‖x‖^d)⁻¹ ≠ 0) hi]
    exact h2

private theorem young {p z c : ℝ} (hp : 1 ≤ p) (hz : 0 ≤ z) (hc : 0 < c) :
    z ≤ c + (c / c ^ p) * z ^ p := by
  rcases le_total z c with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have he : z / c ≤ (z / c)^p := by
      simpa using Real.rpow_le_rpow_of_exponent_le ((one_le_div hc).mpr h) hp
    rw [Real.div_rpow hz hc.le] at he
    rw [div_le_iff₀ hc] at he
    apply le_add_of_nonneg_of_le hc.le
    convert he using 1
    ring_nf

private theorem switch {t : ℝ} {x y : Space d} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    L (2-t) y x = L t x y * (‖y‖ / ‖x‖) := by
  unfold L ker
  rw [norm_sub_rev y, max_comm ‖y‖, Real.rpow_sub (by positivity), Real.rpow_two,
    show ‖x‖ / ‖y‖ = (‖y‖ / ‖x‖)⁻¹ by rw [inv_div],
    Real.inv_rpow (by positivity)]
  field_simp

/-- A pointwise comparison that also works at the endpoint exponent one. -/
private theorem compare {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (f : Space d → ℂ)
    (x y : Space d) (hy : y ≠ 0) :
    ker x y * ‖f y‖ ≤ c * L p⁻¹ x y +
      (c / c^p) * (L (2-p⁻¹) y x * ‖f y‖ ^ p) := by
  have hy' := norm_pos_iff.mpr hy
  by_cases h0 : x = 0
  · subst x
    have hL := L_nn (2-p⁻¹) y 0
    rw [show ker 0 y = 0 by simp [ker], zero_mul]
    exact add_nonneg (mul_nonneg hc.le (L_nn ..)) (by positivity)
  have hx := norm_pos_iff.mpr h0
  have h1 : 0 < p := by linarith
  let z := (‖y‖/‖x‖)^p⁻¹ * ‖f y‖
  have h3 : L p⁻¹ x y * z = ker x y * ‖f y‖ := by
    unfold L z
    rw [← mul_assoc, mul_assoc (ker x y), ← Real.mul_rpow (by positivity) (by positivity),
      div_mul_div_cancel₀ hy'.ne', div_self hx.ne', Real.one_rpow, mul_one]
  have h4 : z^p = (‖y‖/‖x‖) * ‖f y‖ ^ p := by
    unfold z
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow (by positivity) h1.ne']
  rw [← h3, switch hx hy']
  apply (mul_le_mul_of_nonneg_left (young hp (show 0 ≤ z by unfold z; positivity) hc)
    (L_nn p⁻¹ x y)).trans
  rw [h4]
  exact le_of_eq (by ring_nf)

/-- Choose the scale from the output itself to recover the power bound. -/
private theorem normalize {p C I J : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hJ : 0 ≤ J) (h : ∀ c : ℝ, 0 < c → I ≤ c * C + (c / c^p) * J) :
    I ^ p ≤ (C + 1) ^ p * J := by
  have hp' : 0 < p := by linarith
  rcases hI.eq_or_lt with hI|hI
  · rw [← hI, Real.zero_rpow hp'.ne']
    positivity
  let c := I / (C + 1)
  have hc : 0 < c := by unfold c; positivity
  have he : I = c * (C + 1) := by rw [show c = _ from rfl, div_mul_cancel₀ _ (by positivity)]
  have hj : c ≤ (c / c^p) * J := by
    linarith only [he, h c hc]
  have hj' : c^p ≤ J := by
    field_simp at hj
    exact hj
  conv_lhs => rw [he, Real.mul_rpow hc.le (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left hj' (by positivity)

private theorem pointwise (hd : 3 ≤ d) {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (f : Space d → ℂ) (hf : Continuous f)
    (x : Space d) (hua : Integrable (L p⁻¹ x)) (hub : (∫ y, L p⁻¹ x y) ≤ C)
    (hv : Integrable (fun y => L (2-p⁻¹) y x * ‖f y‖ ^ p)) :
    Integrable (fun y => ker x y * ‖f y‖) ∧ ‖majorant f x‖ ^ p ≤
      (C + 1) ^ p * (∫ y, L (2-p⁻¹) y x * ‖f y‖ ^ p) := by
  let _ : NeZero d := ⟨by omega⟩
  have h0 : ∀ᵐ y : Space d, y ≠ 0 := by
    rw [ae_iff]
    simp
  have hi : Integrable (fun y => ker x y * ‖f y‖) := by
    refine (hua.add hv).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold ker radial
      fun_prop
    · filter_upwards [h0] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (ker_nn x y) (norm_nonneg (f y)))]
      simpa using compare hp (c:=1) (by norm_num) f x y hy
  refine ⟨hi, ?_⟩
  have hm : 0 ≤ majorant f x :=
    integral_nonneg fun y => mul_nonneg (ker_nn x y) (norm_nonneg (f y))
  rw [Real.norm_of_nonneg hm]
  refine normalize hp hC hm (integral_nonneg fun y =>
    mul_nonneg (L_nn ..) (by positivity)) ?_
  intro c hc
  have haux := integral_mono_ae hi ((hua.const_mul c).add (hv.const_mul (c / c^p)))
    (h0.mono (fun y hy => compare hp hc f x y hy))
  simp only [Pi.add_apply] at haux
  rw [integral_add (hua.const_mul c) (hv.const_mul (c / c^p)),
    integral_const_mul, integral_const_mul] at haux
  exact haux.trans (add_le_add (mul_le_mul_of_nonneg_left hub hc.le) le_rfl)

private noncomputable def pair (t p : ℝ) (f : Space d → ℂ) (x y : Space d) : ℝ :=
  L t y x * ‖f y‖ ^ p

private theorem pair_nn (t p : ℝ) (f : Space d → ℂ) (x y : Space d) : 0 ≤ pair t p f x y :=
  mul_nonneg (L_nn ..) (by positivity)

private theorem column {p t D : ℝ} (f : Space d → ℂ) (hf : Continuous f)
    (hf' : Integrable (fun y => ‖f y‖ ^ p))
    (hD : ∀ y : Space d, Integrable (L t y) ∧ (∫ x, L t y x) ≤ D) :
    Integrable (Function.uncurry (pair t p f)) (volume.prod volume) ∧
    (∫ x, ∫ y, pair t p f x y) ≤ D * (∫ y, ‖f y‖ ^ p) := by
  have hm : Measurable (Function.uncurry (pair t p f)) := by
    unfold Function.uncurry pair L ker radial
    fun_prop
  have hs : ∀ y, (∫ x, pair t p f x y) ≤ D * ‖f y‖ ^ p := by
    intro y
    unfold pair
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hD y).2 (by positivity)
  have hp : Integrable (Function.uncurry (pair t p f)) (volume.prod volume) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨.of_forall fun y => (hD y).1.mul_const (‖f y‖^p), ?_⟩
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (pair_nn ..)]
    refine (hf'.const_mul D).mono' hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => pair_nn t p f x y))]
    exact hs y
  refine ⟨hp, ?_⟩
  rw [integral_integral_swap hp, ← integral_const_mul]
  exact integral_mono hp.integral_prod_right (hf'.const_mul D) hs

private theorem majorant_sm {f : Space d → ℂ} (hf : Continuous f) :
    StronglyMeasurable (majorant f) := by
  have h : Measurable (fun z : Space d × Space d => ker z.1 z.2 * ‖f z.2‖) := by
    unfold ker radial
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'

private theorem strong (hd : 3 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : Space d → ℂ, Continuous f →
      Integrable (fun y => ‖f y‖ ^ p) →
      (∀ᵐ x ∂volume, Integrable (fun y => ker x y * ‖f y‖)) ∧
      Integrable (fun x => ‖majorant f x‖ ^ p) ∧
      (∫ x, ‖majorant f x‖ ^ p) ≤ A * (∫ y, ‖f y‖ ^ p) := by
  have hp' : 0 < p := by linarith
  have h1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have h2 : 0 < p⁻¹ := by positivity
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C,hC,hc⟩ := row hd h2 (by linarith)
  obtain ⟨D,hD,hdc⟩ := row hd (by linarith : 0 < 2-p⁻¹) (by linarith)
  refine ⟨(C+1)^p * D, by positivity, ?_⟩
  intro f hf hi
  obtain ⟨hJ,hb⟩ := column f hf hi hdc
  have hrow : ∀ᵐ x ∂volume,
      Integrable (fun y => ker x y * ‖f y‖) ∧ ‖majorant f x‖ ^ p ≤
      (C+1)^p * (∫ y, pair (2-p⁻¹) p f x y) :=
    hJ.prod_right_ae.mono fun x hx => pointwise hd hp hC f hf x (hc x).1 (hc x).2 hx
  have hs := hJ.integral_prod_left.const_mul ((C+1)^p)
  have hu : Integrable (fun x => ‖majorant f x‖ ^ p) := by
    refine hs.mono' ?_ ?_
    · have := (majorant_sm hf).measurable
      exact (this.norm.pow_const p).aestronglyMeasurable
    · filter_upwards [hrow] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact hx.2
  refine ⟨hrow.mono fun _ h => h.1, hu, ?_⟩
  rw [mul_assoc]
  refine (integral_mono_ae hu hs (hrow.mono fun _ h => h.2)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem estimate {d : ℕ} (hd : 3 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p < ⊤) :
    ∃ A : ℝ≥0, ∀ f : Space d → ℂ, Continuous f → MemLp f p volume →
      (∀ᵐ x ∂volume, Integrable (fun y => ker x y * ‖f y‖)) ∧
      MemLp (majorant f) p volume ∧
      eLpNorm (majorant f) p volume ≤ (A : ℝ≥0∞) * eLpNorm f p volume := by
  have h0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hp' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hfin.ne hp
  obtain ⟨B,hB,h⟩ := strong hd hp'
  let A : ℝ≥0 := ⟨B ^ p.toReal⁻¹, by positivity⟩
  refine ⟨A, ?_⟩
  intro f hf hfp
  obtain ⟨hi,hm,hb⟩ := h f hf (hfp.integrable_norm_rpow h0 hfin.ne)
  have hmp : MemLp (majorant f) p volume :=
    (integrable_norm_rpow_iff (majorant_sm hf).aestronglyMeasurable h0 hfin.ne).mp hm
  refine ⟨hi, hmp, ?_⟩
  rw [← ofReal_lpNorm hmp, ← ofReal_lpNorm hfp, ← ENNReal.ofReal_coe_nnreal (p:=A),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg A)]
  apply ENNReal.ofReal_le_ofReal
  rw [lpNorm_eq_integral_norm_rpow_toReal h0 hfin.ne hmp.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal h0 hfin.ne hfp.aestronglyMeasurable,
    show (A:ℝ) = B ^ p.toReal⁻¹ from rfl, ← Real.mul_rpow hB (integral_nonneg (fun y => by positivity))]
  exact Real.rpow_le_rpow (integral_nonneg (fun x => by positivity)) hb (by positivity)

end Angular.Schur

/-! ## Removing the radial error -/

namespace Angular.Average
open MeasureTheory Filter Topology OMA.S_mo_248211
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ}

/-! Jensen on each sphere. We put the factor 1/2 into the function u
here, so that the conclusion compares the p-th powers without any constant. -/

section Slice
variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    [CompactSpace α] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {p : ℝ} (hp : 1 ≤ p)
include hp

private lemma integral_lower {v : α → ℂ} (hv : Continuous v)
    (h0 : ∫ x, v x ∂μ = 0) (x : α) :
    ‖v x‖ ^ p ≤ ⨍ y, ‖v x - v y‖ ^ p ∂μ := by
  have hi : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun y => v x - v y) μ := (integrable_const _).sub hi
  have hk : Integrable (fun y => ‖v x - v y‖ ^ p) μ := by
    have hc : Continuous (fun y => ‖v x - v y‖ ^ p) :=
      ((continuous_const.sub hv).norm).rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp0 : 0 ≤ p := by linarith
  have he : ‖v x‖ ≤ ⨍ y, ‖v x - v y‖ ∂μ := by
    have hm : (⨍ y, v x - v y ∂μ) = v x := by
      rw [average_eq, integral_sub (integrable_const _) hi, h0, sub_zero, ← average_eq,
        average_const]
    conv_lhs => rw [← hm]
    exact norm_integral_le_integral_norm _
  refine (Real.rpow_le_rpow (norm_nonneg _) he hp0).trans ?_
  exact (convexOn_rpow hp).map_average_le
    ((continuous_id.rpow_const (fun _ => Or.inr hp0)).continuousOn)
    isClosed_Ici (ae_of_all _ fun _ => norm_nonneg _) hj.norm hk

private lemma half_rpow {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ (y + z) / 2) :
    x ^ p ≤ (y ^ p + z ^ p) / 2 := by
  refine (Real.rpow_le_rpow hx h (by linarith : 0 ≤ p)).trans ?_
  have hf := (convexOn_rpow hp).2
  have hc := hf (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hz)
    (a := (1 : ℝ) / 2) (b := (1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  convert hc using 2 <;> ring

private lemma integral_upper {v : α → ℂ} (hv : Continuous v)
    (h0 : ∫ x, v x ∂μ = 0) {g : α → ℝ} (hg : Integrable (fun x => ‖g x‖ ^ p) μ)
    (hd : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖v x - v y‖ ≤ (‖g x‖ + ‖g y‖) / 2) :
    (∫ x, ‖v x‖ ^ p ∂μ) ≤ ∫ x, ‖g x‖ ^ p ∂μ := by
  let G := fun x => ‖g x‖ ^ p
  have hp0 : 0 ≤ p := by linarith
  have hbound : ∀ᵐ x ∂μ, ‖v x‖ ^ p ≤ (G x + (⨍ y, G y ∂μ)) / 2 := by
    filter_upwards [hd] with x hx
    have hc : Continuous (fun y => ‖v x - v y‖ ^ p) :=
      ((continuous_const.sub hv).norm).rpow_const (fun _ => Or.inr hp0)
    have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun y => (G x + G y) / 2) μ :=
      ((integrable_const (G x)).add hg).div_const _
    have hh : (∫ y, ‖v x - v y‖ ^ p ∂μ) ≤ ∫ y, (G x + G y) / 2 ∂μ := by
      refine integral_mono_ae hi hj ?_
      filter_upwards [hx] with y hy
      exact half_rpow hp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hy
    refine (integral_lower hp hv h0 x).trans ?_
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
    rw [integral_div, integral_add (integrable_const _) hg, integral_const, smul_eq_mul]
    have hm : μ.real Set.univ ≠ 0 := measureReal_univ_pos.ne'
    field_simp
    rfl
  have hc : Continuous (fun x => ‖v x‖ ^ p) :=
    hv.norm.rpow_const (fun _ => Or.inr hp0)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_ae hi ((hg.add (integrable_const _)).div_const _) hbound).trans_eq ?_
  simp only [Pi.add_apply, integral_div, integral_add hg (integrable_const _), integral_average]
  dsimp [G]
  ring

end Slice

private abbrev UnitS (d : ℕ) := Metric.sphere (0 : Space d) 1
private abbrev Ray := Set.Ioi (0 : ℝ)
private abbrev area (d : ℕ) := (volume : Measure (Space d)).toSphere
private abbrev radialMeasure (d : ℕ) :=
  Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1)

private def place (d : ℕ) (z : Ray × UnitS d) : Space d :=
  (z.1 : ℝ) • (z.2 : Space d)

private lemma polar (d : ℕ) [Nontrivial (Space d)] :
    MeasurePreserving (place d) ((radialMeasure d).prod (area d)) volume := by
  have h := measurePreserving_subtype_coe (μa := volume)
    (measurableSet_singleton (0 : Space d)).compl
  rw [restrict_compl_singleton] at h
  have hk := MeasurePreserving.symm (homeomorphUnitSphereProd (Space d)).toMeasurableEquiv
    (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  exact h.comp (hk.comp Measure.measurePreserving_swap)

private lemma place_norm (r : Ray) (θ : UnitS d) : ‖place d (r, θ)‖ = r := by
  have hr : 0 < (r : ℝ) := r.property
  simp [place, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

private lemma lintegral_power {α β : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {μ : Measure α} {p : ℝ} {f : α → β}
    (hp : 0 ≤ p) (hi : Integrable (fun x => ‖f x‖ ^ p) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, ofReal_norm]

private lemma lintegral_compare {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [BorelSpace α] [CompactSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [NeZero μ] {p : ℝ} (hp : 1 ≤ p) {v : α → ℂ} (hv : Continuous v)
    (h0 : ∫ x, v x ∂μ = 0) {g : α → ℝ} (hg : Integrable (fun x => ‖g x‖ ^ p) μ)
    (hd : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖v x - v y‖ ≤ (‖g x‖ + ‖g y‖) / 2) :
    (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ≤ ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  have hp0 : 0 ≤ p := by linarith
  have hc : Continuous (fun x => ‖v x‖ ^ p) :=
    hv.norm.rpow_const (fun _ => Or.inr hp0)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [lintegral_power hp0 hi, lintegral_power hp0 hg]
  exact ENNReal.ofReal_le_ofReal (integral_upper hp hv h0 hg hd)

private def halfQuot (u : SchwartzMap (Space d) ℂ) (x : Space d) : ℂ :=
  u x / (‖x‖ : ℂ) / 2

private lemma halfQuot_place (u : SchwartzMap (Space d) ℂ) (r : Ray) (θ : UnitS d) :
    halfQuot u (place d (r, θ)) = u ((r : ℝ) • (θ : Space d)) / (r : ℝ) / 2 := by
  rw [halfQuot, place_norm]
  rfl

private lemma place_cont (u : SchwartzMap (Space d) ℂ) (r : Ray) :
    Continuous (fun θ : UnitS d => halfQuot u (place d (r, θ))) := by
  simp_rw [halfQuot_place]
  have ht : Continuous (fun θ : UnitS d => (r : ℝ) • (θ : Space d)) :=
    by fun_prop
  exact ((u.continuous.comp ht).div_const _).div_const _

private lemma place_avg {u : SchwartzMap (Space d) ℂ} (hu : ZeroSphericalMean u)
    (r : Ray) : (∫ θ, halfQuot u (place d (r, θ)) ∂area d) = 0 := by
  simp_rw [halfQuot_place]
  rw [integral_div, integral_div, hu _ r.property, zero_div, zero_div]

private lemma place_diff (u : SchwartzMap (Space d) ℂ) (g : Space d → ℝ)
    {x y : Space d} (hxy : ‖x‖ = ‖y‖)
    (h : ‖u x - u y‖ / ‖x‖ ≤ g x + g y) :
    ‖halfQuot u x - halfQuot u y‖ ≤ (‖g x‖ + ‖g y‖) / 2 := by
  rw [halfQuot, halfQuot, ← hxy, ← sub_div, ← sub_div, norm_div, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_norm, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right
    (h.trans (add_le_add (Real.le_norm_self _) (Real.le_norm_self _))) (by norm_num)

private lemma half_compare [Nontrivial (Space d)] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p < ⊤) {u : SchwartzMap (Space d) ℂ} {g : Space d → ℝ}
    (hu : ZeroSphericalMean u) (hg : MemLp g p volume)
    {E : Set (Space d)} (hE : ∀ᵐ x ∂volume, x ∈ E)
    (hpair : ∀ x ∈ E, ∀ z ∈ E, ‖x‖ = ‖z‖ → x ≠ 0 →
      ‖u x - u z‖ / ‖x‖ ≤ g x + g z) :
    eLpNorm (halfQuot u) p volume ≤ eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp'.ne hp
  have hq : AEStronglyMeasurable (halfQuot u) volume := by
    apply Measurable.aestronglyMeasurable
    unfold halfQuot
    exact (u.continuous.measurable.div (Complex.continuous_ofReal.measurable.comp
      continuous_norm.measurable)).div measurable_const
  have hpol := polar d
  have hu' := hq.comp_measurePreserving hpol
  have hg' := hg.aestronglyMeasurable.comp_measurePreserving hpol
  rw [← eLpNorm_comp_measurePreserving hq hpol,
    ← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hpol,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp'.ne,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp'.ne,
    lintegral_prod _ (hu'.enorm.pow_const _),
    lintegral_prod _ (hg'.enorm.pow_const _)]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  have hi := hg.integrable_norm_rpow hp0 hp'.ne
  have hi' := (hpol.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hgood := Measure.ae_ae_of_ae_prod (hpol.quasiMeasurePreserving.ae hE)
  let : NeZero (area d) := ⟨Measure.toSphere_ne_zero _⟩
  filter_upwards [hi'.prod_right_ae, hgood] with r hr he
  refine lintegral_compare hp1 (place_cont u r) (place_avg hu r)
    (g := fun θ => g (place d (r, θ))) hr ?_
  filter_upwards [he] with θ hθ
  filter_upwards [he] with φ hφ
  have hnorm : ‖place d (r, θ)‖ = ‖place d (r, φ)‖ := by rw [place_norm, place_norm]
  have hn : place d (r, θ) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [place_norm]
    exact r.property
  exact place_diff u g hnorm (hpair _ hθ _ hφ hnorm hn)

theorem lift {d : ℕ} (hd : 3 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p < ⊤) :
    ∃ B : ℝ≥0, ∀ (u : SchwartzMap (Space d) ℂ) (g : Space d → ℝ),
      ZeroSphericalMean u → MemLp g p volume → (∀ᵐ x ∂volume, 0 ≤ g x) →
      (∃ E : Set (Space d), (∀ᵐ x ∂volume, x ∈ E) ∧ ∀ x ∈ E, ∀ z ∈ E,
        ‖x‖ = ‖z‖ → x ≠ 0 → ‖u x - u z‖ / ‖x‖ ≤ g x + g z) →
      eLpNorm (fun x => u x / (‖x‖ : ℂ)) p volume ≤ (B : ℝ≥0∞) * eLpNorm g p volume := by
  refine ⟨2, ?_⟩
  rintro u g hu hg _ ⟨E, hE, hpair⟩
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have h := half_compare hp hp' hu hg hE hpair
  have he : (fun x : Space d => u x / (‖x‖ : ℂ)) = (2 : ℂ) • halfQuot u := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, halfQuot]
    ring
  rw [he, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_ofNat,
    ENNReal.ofReal_ofNat, ENNReal.coe_ofNat]
  exact mul_le_mul_right h _

end
end Angular.Average

/-! ## Failure at infinity -/

namespace Angular.Endpoint
open MeasureTheory Filter Topology OMA.S_mo_248211
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace
noncomputable section
variable {d : ℕ}

open scoped Pointwise

private lemma sphere_flip :
    MeasurePreserving (fun θ : Metric.sphere (0 : Space d) 1 => -θ)
      (volume : Measure (Space d)).toSphere (volume : Measure (Space d)).toSphere := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, Measure.toSphere_apply' _ (measurable_neg hs),
    Measure.toSphere_apply' _ hs]
  have hflip :
      (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ((fun θ : Metric.sphere (0 : Space d) 1 => -θ) ⁻¹' s))) =
        (fun x : Space d => -x) ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨-θ, hθ, rfl⟩, smul_neg r (θ : Space d)⟩
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, he⟩
      change r • (θ : Space d) = -x at he
      exact ⟨r, hr, _, ⟨-θ, by simpa, rfl⟩, (smul_neg r (θ : Space d)).trans (by rw [he, neg_neg])⟩
  rw [hflip]
  congr 1
  exact (Measure.measurePreserving_neg volume).measure_preimage_emb
    (Homeomorph.neg (Space d)).measurableEmbedding _

private lemma sphere_odd {u : SchwartzMap (Space d) ℂ} (ho : ∀ x, u (-x) = -u x) :
    ZeroSphericalMean u := by
  intro r _
  have h := (sphere_flip (d := d)).integral_comp
    (Homeomorph.neg _).measurableEmbedding (fun θ => u (r • (θ : Space d)))
  simp only [coe_neg_sphere, smul_neg, ho, integral_neg] at h
  exact neg_eq_self.mp h

open scoped ContDiff in
private lemma bump (e : Space d) (he : ‖e‖ = 1) :
    ∃ v : SchwartzMap (Space d) ℂ, (∀ x, v (-x) = -v x) ∧
      ∀ᶠ t : ℝ in 𝓝 0, v (t • e) = t := by
  let b : ContDiffBump (0 : Space d) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : Space d → ℂ := fun x => b x • (⟪e, x⟫ : ℂ)
  have hc : HasCompactSupport f := b.hasCompactSupport.smul_right
  have hd : ContDiff ℝ ∞ f := by
    have h : ContDiff ℝ ∞ (fun x : Space d => (⟪e, x⟫ : ℂ)) := by
      exact Complex.ofRealCLM.contDiff.comp ((innerSL ℝ e).contDiff)
    exact b.contDiff.smul h
  refine ⟨hc.toSchwartzMap hd, ?_, ?_⟩
  · intro x
    change f (-x) = -f x
    simp [f, b.neg]
  · have ht : Tendsto (fun t : ℝ => t • e) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t • e) by fun_prop).tendsto (0 : ℝ)
    filter_upwards [ht.eventually b.eventuallyEq_one] with t h
    change f (t • e) = t
    change b (t • e) = 1 at h
    simp [f, h, real_inner_smul_right, he]

private def symbol (v : SchwartzMap (Space d) ℂ) (ξ : Space d) : ℂ :=
  (2 * Real.pi * ‖ξ‖) • 𝓕 (v : Space d → ℂ) ξ

private lemma symbol_int (v : SchwartzMap (Space d) ℂ) : Integrable (symbol v) := by
  have hc : Continuous (symbol v) := by
    exact (continuous_const.mul continuous_norm).smul (𝓕 v).continuous
  rw [← integrable_norm_iff hc.aestronglyMeasurable]
  have h := ((𝓕 v).integrable_pow_mul volume 1).const_mul (2 * Real.pi)
  refine h.congr (ae_of_all _ fun ξ => ?_)
  change _ = ‖(2 * Real.pi * ‖ξ‖) • (𝓕 v) ξ‖
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one, ← mul_assoc]

private lemma fourier_odd (v : Space d → ℂ) (ho : ∀ x, v (-x) = -v x) (ξ : Space d) :
    𝓕 v (-ξ) = - 𝓕 v ξ := by
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  simp only [ho, Real.fourier_eq, smul_neg, integral_neg]

private lemma nabla_zero (v : SchwartzMap (Space d) ℂ) (ho : ∀ x, v (-x) = -v x) :
    absNabla v 0 = 0 := by
  have hs : ∀ ξ, symbol v (-ξ) = - symbol v ξ := by
    intro ξ
    simp only [symbol, norm_neg, fourier_odd _ ho, smul_neg]
  change 𝓕⁻ (symbol v) 0 = 0
  rw [Real.fourierInv_eq_fourier_neg]
  have h := fourier_odd _ hs 0
  rw [neg_zero] at h ⊢
  exact neg_eq_self.mp h.symm

private lemma nabla_cts (v : SchwartzMap (Space d) ℂ) : Continuous (absNabla v) := by
  have hc : Continuous (𝓕 (symbol v)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (symbol_int v)
  change Continuous (𝓕⁻ (symbol v))
  simp_rw [show 𝓕⁻ (symbol v) = (fun x => 𝓕 (symbol v) (-x)) from
    funext (Real.fourierInv_eq_fourier_neg _)]
  exact hc.comp continuous_neg

private lemma nabla_bound (v : SchwartzMap (Space d) ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖absNabla v x‖ ≤ M := by
  refine ⟨∫ ξ, ‖symbol v ξ‖, integral_nonneg (fun _ => norm_nonneg _), fun x => ?_⟩
  change ‖𝓕⁻ (symbol v) x‖ ≤ _
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Circle.norm_smul, le_refl]

private lemma nabla_tail (v : SchwartzMap (Space d) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ x, K < ‖x‖ → ‖absNabla v x‖ ≤ ε := by
  have ht : Tendsto (𝓕 (symbol v)) (cocompact (Space d)) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  obtain ⟨s, hs, h⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp ht ε hε)
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.mp hs.isBounded
  refine ⟨K, fun x hx => ?_⟩
  change ‖𝓕⁻ (symbol v) x‖ ≤ ε
  rw [Real.fourierInv_eq_fourier_neg]
  have hh : -x ∈ sᶜ := fun hx' => hx.not_ge (by simpa using hK (-x) hx')
  simpa using (show dist (𝓕 (symbol v) (-x)) 0 < ε from h hh).le

private lemma nabla_add (v w : SchwartzMap (Space d) ℂ) (x : Space d) :
    absNabla (v + w) x = absNabla v x + absNabla w x := by
  have h : symbol (v + w) = (fun ξ => symbol v ξ + symbol w ξ) := by
    funext ξ
    change (2 * Real.pi * ‖ξ‖) • (𝓕 (v + w)) ξ =
      (2 * Real.pi * ‖ξ‖) • (𝓕 v) ξ + (2 * Real.pi * ‖ξ‖) • (𝓕 w) ξ
    rw [show 𝓕 (v + w) = 𝓕 v + 𝓕 w from map_add (SchwartzMap.fourierTransformCLM ℂ) v w]
    exact smul_add _ _ _
  change 𝓕⁻ (symbol (v + w)) x = 𝓕⁻ (symbol v) x + 𝓕⁻ (symbol w) x
  simp only [h, Real.fourierInv_eq_fourier_neg, Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff _).mpr (symbol_int v))
    ((Real.fourierIntegral_convergent_iff _).mpr (symbol_int w))

private def rescale (v : SchwartzMap (Space d) ℂ) (R : ℝ) (hR : 0 < R) :
    SchwartzMap (Space d) ℂ :=
  R⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 R hR.ne')) v

private lemma rescale_apply (v : SchwartzMap (Space d) ℂ) (R : ℝ) (hR : 0 < R)
    (x : Space d) : rescale v R hR x = R⁻¹ • v (R • x) := rfl

private lemma fourier_scale (f : Space d → ℂ) (c R : ℝ) (hR : 0 < R) (ξ : Space d) :
    𝓕 (fun x => c • f (R • x)) ξ =
      c • (R ^ Module.finrank ℝ (Space d))⁻¹ • 𝓕 f (R⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq,
    ← Measure.integral_comp_smul_of_nonneg volume _ R (hR := hR.le), ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    inv_mul_cancel₀ hR.ne', one_mul]
  exact smul_comm (𝐞 (-⟪x, ξ⟫)) c (f (R • x))

private lemma nabla_scale (v : SchwartzMap (Space d) ℂ) (R : ℝ) (hR : 0 < R)
    (x : Space d) : absNabla (rescale v R hR) x = absNabla v (R • x) := by
  let D := Module.finrank ℝ (Space d)
  have h : symbol (rescale v R hR) =
      (fun ξ => (R ^ D)⁻¹ • symbol v (R⁻¹ • ξ)) := by
    funext ξ
    change (2 * Real.pi * ‖ξ‖) • 𝓕 (fun x => R⁻¹ • v (R • x)) ξ = _
    rw [fourier_scale _ _ _ hR]
    simp only [symbol, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), smul_smul]
    congr 1
    dsimp [D]
    ring
  change 𝓕⁻ (symbol (rescale v R hR)) x = 𝓕⁻ (symbol v) (R • x)
  rw [h, Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    fourier_scale _ _ _ (inv_pos.mpr hR), inv_inv, inv_pow, inv_inv, smul_neg,
    inv_smul_smul₀ (pow_ne_zero _ hR.ne')]

/-- A new dilate contributes one to the slope, and a uniformly small amount to the
supremum. Near the origin the old multiplier is small, away from it the new one is. -/
private lemma stack {e : Space d} {v : SchwartzMap (Space d) ℂ}
    (ho : ∀ x, v (-x) = -v x) (hv : ∀ᶠ t : ℝ in 𝓝 0, v (t • e) = t)
    {M : ℝ} (hM : ∀ x, ‖absNabla v x‖ ≤ M) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : SchwartzMap (Space d) ℂ, (∀ x, u (-x) = -u x) ∧
      (∀ᶠ t : ℝ in 𝓝 0, u (t • e) = (n + 1 : ℂ) * t) ∧
      ∀ x, ‖absNabla u x‖ ≤ M + ε := by
  induction n generalizing ε with
  | zero =>
    refine ⟨v, ho, by simpa using hv, fun x => (hM x).trans (le_add_of_nonneg_right hε.le)⟩
  | succ n ih =>
    obtain ⟨u, hu, hs, hb⟩ := ih (half_pos hε)
    obtain ⟨δ, hδ, hd⟩ := (Metric.continuousAt_iff (a := 0)).mp (nabla_cts u).continuousAt
      (ε / 2) (half_pos hε)
    obtain ⟨K, hK⟩ := nabla_tail v (half_pos hε)
    obtain ⟨R, hR, hRK⟩ : ∃ R : ℝ, 0 < R ∧ K < R * δ := by
      obtain ⟨R, h⟩ := exists_gt (max 0 (K / δ))
      exact ⟨R, (max_lt_iff.mp h).1, (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) h)⟩
    refine ⟨u + rescale v R hR, ?_, ?_, ?_⟩
    · intro x
      simp only [add_apply, hu, rescale_apply, smul_neg, ho, neg_add]
    · have hT : Tendsto (fun t => R * t) (𝓝 0) (𝓝 0) := by
        simpa using (show Continuous (fun t => R * t) by fun_prop).tendsto 0
      filter_upwards [hs, hT.eventually hv] with t ht hscale
      rw [add_apply, ht, rescale_apply, smul_smul, hscale, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_mul, inv_mul_cancel_left₀ (by exact_mod_cast hR.ne')]
      push_cast
      ring
    · intro x
      rw [nabla_add, nabla_scale]
      refine (norm_add_le _ _).trans ?_
      by_cases hx : ‖x‖ < δ
      · have hu' := hd (x := x) (by simpa using hx)
        rw [nabla_zero u hu, dist_zero_right] at hu'
        linarith [hM (R • x)]
      · have hl : K < ‖R • x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
          exact hRK.trans_le (mul_le_mul_of_nonneg_left (le_of_not_gt hx) hR.le)
        linarith [hb x, hK _ hl]

private lemma pointwise (u : SchwartzMap (Space d) ℂ) (hu : ∀ x, u (-x) = -u x)
    {A : ℝ} (hA : 0 ≤ A)
    (h : eLpNorm (fun x : Space d => u x / (‖x‖ : ℂ)) ∞ volume ≤ ENNReal.ofReal A)
    (x : Space d) : ‖u x‖ ≤ A * ‖x‖ := by
  rw [eLpNorm_exponent_top] at h
  have hae : ∀ᵐ y : Space d, ‖u y‖ ≤ A * ‖y‖ := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun y => u y / (‖y‖ : ℂ)) volume] with y hy
    by_cases h0 : y = 0
    · have hu0 := hu 0
      rw [neg_zero] at hu0
      simp [h0, neg_eq_self.mp hu0.symm]
    · have hh : ‖u y / (‖y‖ : ℂ)‖ ≤ A := by
        rw [← ENNReal.ofReal_le_ofReal_iff hA, ofReal_norm]
        exact hy.trans h
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_le_iff₀ (norm_pos_iff.mpr h0)] at hh
  have hc : IsClosed {y : Space d | ‖u y‖ ≤ A * ‖y‖} :=
    isClosed_le u.continuous.norm (continuous_const.mul continuous_norm)
  change x ∈ {y : Space d | ‖u y‖ ≤ A * ‖y‖}
  rw [← hc.closure_eq]
  exact Measure.dense_of_ae hae x

theorem impossible {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ C : ℝ≥0, ∀ u : SchwartzMap (Space d) ℂ, ZeroSphericalMean u →
      eLpNorm (fun x : Space d => u x / (‖x‖ : ℂ)) ∞ volume ≤
        (C : ℝ≥0∞) * eLpNorm (absNabla u) ∞ volume := by
  rintro ⟨C, hC⟩
  let e : Space d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨v, ho, hv⟩ := bump e he
  obtain ⟨M, hM, hb⟩ := nabla_bound v
  obtain ⟨n, hn⟩ := exists_nat_gt (C * (M + 1) : ℝ)
  obtain ⟨u, hu, hs, hg⟩ := stack ho hv hb n (show (0 : ℝ) < 1 by norm_num)
  have hg' : eLpNorm (absNabla u) ∞ volume ≤ ENNReal.ofReal (M + 1) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hg)
  have h := (hC u (sphere_odd hu)).trans (mul_le_mul_right hg' (C : ℝ≥0∞))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h
  obtain ⟨t, ht, hh⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  have hp : 0 < t := ht
  have hl := pointwise u hu (by positivity) h (t • e)
  rw [hh, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast, Complex.norm_real,
    norm_smul, he, mul_one] at hl
  have := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hp.ne')).mp hl
  push_cast at this
  linarith

end
end Angular.Endpoint

namespace Angular

/-- The Hardy estimate on the complement of radial functions for all finite exponents. -/
theorem finite_range {d : ℕ} (hd : 3 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p < ⊤) :
    ∃ C : ℝ≥0, ∀ u : SchwartzMap (Space d) ℂ, ZeroSphericalMean u →
      eLpNorm (fun x => u x / (‖x‖ : ℂ)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm (absNabla u) p volume := by
  obtain ⟨A,hA⟩ := Schur.estimate hd hp hfin
  obtain ⟨B,hB⟩ := Average.lift hd hp hfin
  let k := Absolutely.factor d
  refine ⟨B * k * A + 1, fun u hu => ?_⟩
  have hc := Absolutely.continuous_nabla u
  by_cases hi : eLpNorm (absNabla u) p volume = ⊤
  · rw [hi, ENNReal.mul_top (by positivity)]
    exact le_top
  have hf : MemLp (absNabla u) p volume := ⟨hc.aestronglyMeasurable, lt_top_iff_ne_top.mpr hi⟩
  obtain ⟨he,hm,hl⟩ := hA (absNabla u) hc hf
  have hgg : ∀ᵐ x ∂volume, 0 ≤ ((k:ℝ) • majorant (absNabla u)) x := by
    filter_upwards with x
    change 0 ≤ (k:ℝ) * ∫ y, ker x y * ‖absNabla u y‖
    apply mul_nonneg k.coe_nonneg
    apply integral_nonneg
    intro y
    change 0 ≤ ker x y * ‖absNabla u y‖
    unfold ker
    positivity
  apply le_trans (hB u _ hu (hm.const_smul (k:ℝ)) hgg ?_)
  · rw [eLpNorm_const_smul, show ‖(k:ℝ)‖ₑ = (k:ℝ≥0∞) by simp]
    apply le_trans (mul_le_mul_right (mul_le_mul_right hl (k:ℝ≥0∞)) (B:ℝ≥0∞))
    simp only [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_mul, ← mul_assoc]
    gcongr
    simp
  · refine ⟨{x | Integrable (fun y => ker x y * ‖absNabla u y‖) volume}, he, ?_⟩
    intro x hx z hz h hne
    exact Absolutely.oscillation hd x z hne h u hx hz

/-- Sharp range, with the literal order-one Fourier multiplier at both endpoints. -/
theorem sharp :
    ∀ (d : ℕ) (_hd : 3 ≤ d) (p : ℝ≥0∞) (_hp : 1 ≤ p),
      (∃ C : ℝ≥0, ∀ u : SchwartzMap (Space d) ℂ, ZeroSphericalMean u →
        eLpNorm (fun x => u x / (‖x‖ : ℂ)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm (absNabla u) p volume) ↔ p < ⊤ := by
  intro d hd p hp
  refine ⟨fun h => lt_top_iff_ne_top.mpr ?_, finite_range hd hp⟩
  rintro rfl
  exact Endpoint.impossible hd h

end Angular

theorem OMA.solution : type_of% @OMA.S_mo_248211.main := Angular.sharp
