-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The strip envelope for the second Mellin moment of 234446.a1

For the normalized Fourier series with coefficients bounded by `2n`, the
kernel `z² exp(z) f(i exp(z) / sqrt(N))` is holomorphic on a neighbourhood
of the strip `|im z| ≤ 1`. The Fricke relation supplies evenness. On the
right half of the strip, the weighted geometric series bounds the
Fourier expansion. Reflecting gives an integrable majorant of mass
`16 * 161² * 160³`, as used in the quadrature error estimate.
-/

open Complex Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace LeftToSolve.BSD

noncomputable section

private def mellinFourierTerm (a : ℕ → ℂ) (α : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  a n * Complex.exp (-(α : ℂ) * (n : ℂ) * Complex.exp z)

/-- The second-moment kernel for the normalized Fourier expansion. -/
def mellinSecondKernel (a : ℕ → ℂ) (α : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 * Complex.exp z * ∑' n : ℕ, mellinFourierTerm a α n z

private theorem norm_mellinFourierTerm (a : ℕ → ℂ) (α : ℝ) (n : ℕ) (z : ℂ) :
    ‖mellinFourierTerm a α n z‖ =
      ‖a n‖ * Real.exp (-α * Real.exp z.re * Real.cos z.im) ^ n := by
  rw [mellinFourierTerm, norm_mul, Complex.norm_exp]
  have reEq : (-(α : ℂ) * (n : ℂ) * Complex.exp z).re =
      (n : ℝ) * (-α * Real.exp z.re * Real.cos z.im) := by
    simp [mul_re, mul_im, Complex.exp_re]
    ring
  rw [reEq, Real.exp_nat_mul]

private theorem fourier_majorant_le {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n)
    {α : ℝ} {z : ℂ} {r : ℝ} (hr : Real.exp (-α * Real.exp z.re * Real.cos z.im) ≤ r)
    (n : ℕ) : ‖mellinFourierTerm a α n z‖ ≤ 2 * ((n : ℝ) * r ^ n) := by
  rw [norm_mellinFourierTerm, ← mul_assoc]
  have expNonnegative := (Real.exp_pos (-α * Real.exp z.re * Real.cos z.im)).le
  exact mul_le_mul (ha n) (pow_le_pow_left₀ expNonnegative hr n) (by positivity)
    (by positivity)

private theorem cos_ge_of_abs_le {b y : ℝ} (hy : |y| ≤ b) :
    1 - b ^ 2 / 2 ≤ Real.cos y := by
  have hsq : y ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  exact (by linarith : 1 - b ^ 2 / 2 ≤ 1 - y ^ 2 / 2).trans Real.one_sub_sq_div_two_le_cos

/-- Holomorphy follows from a locally uniform weighted geometric majorant. -/
theorem differentiableAt_mellinSecondKernel {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n)
    {α : ℝ} (hα : 0 < α) (z : ℂ) (hz : |z.im| ≤ 1) :
    DifferentiableAt ℂ (mellinSecondKernel a α) z := by
  let U := {w : ℂ | z.re - 1 < w.re ∧ |w.im| < (4 / 3 : ℝ)}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_im.abs continuous_const)
  have hzU : z ∈ U := ⟨by linarith, hz.trans_lt (by norm_num)⟩
  let r := Real.exp (-α * Real.exp (z.re - 1) / 9)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) (Real.exp_pos _))
      (by norm_num)
  have geom := (hasSum_coe_mul_geometric_of_norm_lt_one hr1).summable.mul_left (2 : ℝ)
  have seriesDiff : DifferentiableAt ℂ (fun w : ℂ ↦ ∑' n : ℕ, mellinFourierTerm a α n w) z := by
    refine (Complex.differentiableOn_tsum_of_summable_norm geom
      (fun n ↦ Differentiable.differentiableOn (by unfold mellinFourierTerm; fun_prop)) hU
      (fun n w hw ↦ ?_)).differentiableAt (hU.mem_nhds hzU)
    apply fourier_majorant_le ha _ n
    apply Real.exp_le_exp.mpr
    have cosLower : (1 / 9 : ℝ) ≤ Real.cos w.im := by
      have := cos_ge_of_abs_le hw.2.le
      norm_num at this
      exact this
    have expoLower : Real.exp (z.re - 1) * (1 / 9) ≤ Real.exp w.re * Real.cos w.im :=
      mul_le_mul (Real.exp_le_exp.mpr hw.1.le) cosLower (by norm_num) (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left expoLower hα.le
    linarith
  unfold mellinSecondKernel
  exact (show DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 * Complex.exp w) z by fun_prop).mul seriesDiff

private def mellinEnvelopeRight (x : ℝ) : ℝ :=
  4 * 161 ^ 2 * (Real.exp x) ^ 3 * Real.exp (-Real.exp x / 160)

/-- The real majorant on both horizontal halves of the Mellin strip. -/
def mellinStripEnvelope (x : ℝ) : ℝ := mellinEnvelopeRight |x|

private theorem norm_mellinSecondKernel_of_nonneg {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n) {α : ℝ} (hα : (1 / 78 : ℝ) ≤ α)
    (z : ℂ) (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1) :
    ‖mellinSecondKernel a α z‖ ≤ mellinStripEnvelope z.re := by
  let t := Real.exp z.re
  let r := Real.exp (-t / 160)
  have ht : 1 ≤ t := Real.one_le_exp hx
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
  have cosLower : (1 / 2 : ℝ) ≤ Real.cos z.im := by
    have := cos_ge_of_abs_le hy
    norm_num at this
    exact this
  have expLe : Real.exp (-α * Real.exp z.re * Real.cos z.im) ≤ r := by
    apply Real.exp_le_exp.mpr
    have αt : (1 / 78 : ℝ) * t ≤ α * t := mul_le_mul_of_nonneg_right hα (by linarith)
    have tcos : (1 / 78 : ℝ) * t * (1 / 2) ≤ α * t * Real.cos z.im :=
      mul_le_mul αt cosLower (by norm_num) (by positivity)
    change -α * t * Real.cos z.im ≤ -t / 160
    linarith
  have geom := (hasSum_coe_mul_geometric_of_norm_lt_one hr1).summable.mul_left (2 : ℝ)
  have summableNorm : Summable (fun n : ℕ ↦ ‖mellinFourierTerm a α n z‖) :=
    geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fourier_majorant_le ha expLe)
  have seriesBound :
      ‖∑' n : ℕ, mellinFourierTerm a α n z‖ ≤ 2 * r / (1 - r) ^ 2 := by
    refine (norm_tsum_le_tsum_norm summableNorm).trans ((summableNorm.tsum_le_tsum
      (fourier_majorant_le ha expLe) geom).trans_eq ?_)
    rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hr1]
    ring
  have rLe : r ≤ 160 / 161 := by
    dsimp [r]
    rw [neg_div, Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have eLo := Real.add_one_le_exp (t / 160)
    linarith
  have rDen : (1 / 161 : ℝ) ≤ 1 - r := by linarith
  have seriesBound' : ‖∑' n : ℕ, mellinFourierTerm a α n z‖ ≤ 2 * 161 ^ 2 * r := by
    refine seriesBound.trans ?_
    apply (div_le_iff₀ (by positivity : 0 < (1 - r) ^ 2)).mpr
    have denSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 161) rDen 2
    have := mul_le_mul_of_nonneg_left denSq (by positivity : 0 ≤ 2 * 161 ^ 2 * r)
    norm_num at this
    linarith
  have xLe : z.re ≤ t := by linarith [Real.add_one_le_exp z.re]
  have xy : ‖z‖ ^ 2 ≤ 2 * t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    have xSq := pow_le_pow_left₀ hx xLe 2
    have ySq := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at ySq
    nlinarith
  simp only [mellinSecondKernel, norm_mul, norm_pow, Complex.norm_exp]
  calc
    ‖z‖ ^ 2 * t * ‖∑' n : ℕ, mellinFourierTerm a α n z‖ ≤
        2 * t ^ 2 * t * (2 * 161 ^ 2 * r) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right xy (Real.exp_pos _).le) seriesBound'
        (norm_nonneg _) (by positivity)
    _ = mellinStripEnvelope z.re := by
      rw [mellinStripEnvelope, abs_of_nonneg hx]
      dsimp [mellinEnvelopeRight, t, r]
      ring

/-- The strip majorant applies on both sides after the Fricke evenness input. -/
theorem norm_mellinSecondKernel_le_stripEnvelope {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n) {α : ℝ} (hα : (1 / 78 : ℝ) ≤ α)
    (even : Function.Even (mellinSecondKernel a α)) (z : ℂ) (hz : |z.im| ≤ 1) :
    ‖mellinSecondKernel a α z‖ ≤ mellinStripEnvelope z.re := by
  by_cases h : 0 ≤ z.re
  · exact norm_mellinSecondKernel_of_nonneg ha hα z h hz
  · rw [← even z]
    have hb := norm_mellinSecondKernel_of_nonneg ha hα (-z) (by simpa using (le_of_not_ge h))
      (by simpa using hz)
    simpa [mellinStripEnvelope] using hb

private def mellinWeight (t : ℝ) : ℝ := t ^ 2 * Real.exp (-t / 160)

private theorem mellinWeight_integrable : IntegrableOn mellinWeight (Ioi (0 : ℝ)) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := 1 / 160)
    (by norm_num) (by norm_num) (by norm_num)
  change IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-t / 160)) (Ioi (0 : ℝ))
  simpa [Real.rpow_two, neg_mul, div_eq_mul_inv, mul_comm] using this

private theorem mellinWeight_integral : (∫ t in Ioi (0 : ℝ), mellinWeight t) = 2 * 160 ^ 3 := by
  calc
    (∫ t in Ioi (0 : ℝ), mellinWeight t) =
        ∫ t : ℝ in Ioi (0 : ℝ), t ^ (3 - 1 : ℝ) * Real.exp (-((1 / 160 : ℝ) * t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [mellinWeight, show (3 - 1 : ℝ) = 2 by norm_num, Real.rpow_two]
      ring_nf
    _ = (1 / (1 / 160 : ℝ)) ^ (3 : ℝ) * Real.Gamma 3 :=
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by norm_num)
    _ = 2 * 160 ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num

private theorem mellinEnvelopeRight_eq (x : ℝ) :
    mellinEnvelopeRight x = 4 * 161 ^ 2 * (Real.exp x * mellinWeight (Real.exp x)) := by
  unfold mellinEnvelopeRight mellinWeight
  ring

private theorem mellinEnvelopeRight_integrable : IntegrableOn mellinEnvelopeRight (Ioi (0 : ℝ)) := by
  rw [show mellinEnvelopeRight = _ from funext mellinEnvelopeRight_eq]
  apply Integrable.const_mul
  change IntegrableOn (fun x ↦ Real.exp x • mellinWeight (Real.exp x)) (Ioi (0 : ℝ))
  apply (integrableOn_comp_exp_Ioi mellinWeight 0).mpr
  rw [Real.exp_zero]
  exact mellinWeight_integrable.mono_set (Ioi_subset_Ioi (by norm_num))

/-- The envelope is integrable on the real line. -/
theorem integrable_mellinStripEnvelope : Integrable mellinStripEnvelope := by
  have hi : IntegrableOn mellinStripEnvelope (Ioi (0 : ℝ)) := by
    apply (integrableOn_congr_fun ?_ measurableSet_Ioi).mp mellinEnvelopeRight_integrable
    intro x hx
    rw [mellinStripEnvelope, abs_of_nonneg (le_of_lt hx)]
  have hc : IntegrableOn mellinStripEnvelope (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let negEmbedding : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [negEmbedding.integrableOn_map_iff]
    simp_rw [Function.comp_def, mellinStripEnvelope, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hi
  simpa [Iic_union_Ioi] using hc.union hi

/-- The strip mass bound appearing in the second-derivative quadrature certificate. -/
theorem integral_mellinStripEnvelope_le :
    (∫ x : ℝ, mellinStripEnvelope x) ≤ 16 * 161 ^ 2 * 160 ^ 3 := by
  rw [show (∫ x : ℝ, mellinStripEnvelope x) = 2 * ∫ x in Ioi (0 : ℝ), mellinEnvelopeRight x
        from integral_comp_abs]
  simp_rw [mellinEnvelopeRight_eq]
  rw [integral_const_mul, show (∫ x in Ioi (0 : ℝ), Real.exp x * mellinWeight (Real.exp x)) =
    ∫ t in Ioi (1 : ℝ), mellinWeight t by
      simpa [smul_eq_mul] using integral_comp_exp_Ioi mellinWeight 0]
  have mass := setIntegral_mono_set (s := Ioi (1 : ℝ)) mellinWeight_integrable
    (Eventually.of_forall (fun x ↦ by unfold mellinWeight; positivity))
    (Eventually.of_forall (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1)))
  rw [mellinWeight_integral] at mass
  calc
    2 * (4 * 161 ^ 2 * ∫ t in Ioi (1 : ℝ), mellinWeight t) ≤
        2 * (4 * 161 ^ 2 * (2 * 160 ^ 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass (by positivity)) (by positivity)
    _ = _ := by ring

private theorem mellinStripEnvelope_nonneg (x : ℝ) : 0 ≤ mellinStripEnvelope x := by
  unfold mellinStripEnvelope mellinEnvelopeRight
  positivity

private theorem mellinStripEnvelope_isBigO :
    mellinStripEnvelope =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (4 * 161 ^ 2 * (120 * 160 ^ 5)) ?_
  have absTop : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop := by
    simpa only [Real.norm_eq_abs] using
      (show Tendsto (fun x : ℝ ↦ ‖x‖) (cocompact ℝ) atTop from tendsto_norm_cocompact_atTop)
  filter_upwards [absTop.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mellinStripEnvelope_nonneg x), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_neg (abs_nonneg _),
    Real.rpow_two, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < |x| ^ 2)).mpr
  let t := Real.exp |x|
  have ht : 0 < t := Real.exp_pos _
  have xLe : |x| ≤ t := by linarith [Real.add_one_le_exp |x|]
  have expBound : t ^ 5 * Real.exp (-t / 160) ≤ 120 * 160 ^ 5 := by
    have e := Real.pow_div_factorial_le_exp (x := t / 160) (by positivity) 5
    norm_num [Nat.factorial_succ] at e
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    convert mul_le_mul_of_nonneg_left e (by positivity : (0 : ℝ) ≤ 120 * 160 ^ 5) using 1
    ring
  calc
    mellinStripEnvelope x * |x| ^ 2 ≤ mellinStripEnvelope x * t ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) xLe 2)
        (mellinStripEnvelope_nonneg x)
    _ = 4 * 161 ^ 2 * (t ^ 5 * Real.exp (-t / 160)) := by
      unfold mellinStripEnvelope mellinEnvelopeRight
      dsimp [t]
      ring
    _ ≤ 4 * 161 ^ 2 * (120 * 160 ^ 5) :=
      mul_le_mul_of_nonneg_left expBound (by norm_num)

/-- The majorant vanishes at both horizontal ends of the strip. -/
theorem mellinStripEnvelope_tendsto :
    Tendsto mellinStripEnvelope atTop (𝓝 0) ∧ Tendsto mellinStripEnvelope atBot (𝓝 0) := by
  have absTop : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop := by
    simpa only [Real.norm_eq_abs] using
      (show Tendsto (fun x : ℝ ↦ ‖x‖) (cocompact ℝ) atTop from tendsto_norm_cocompact_atTop)
  have h := mellinStripEnvelope_isBigO.trans_tendsto
    ((tendsto_rpow_neg_atTop (by norm_num : 0 < (2 : ℝ))).comp absTop)
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at h
  exact ⟨h.2, h.1⟩

/-- Real-axis decay sufficient for Poisson summation. -/
theorem mellinSecondKernel_isBigO {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n)
    {α : ℝ} (hα : (1 / 78 : ℝ) ≤ α) (even : Function.Even (mellinSecondKernel a α)) :
    (fun x : ℝ ↦ mellinSecondKernel a α x) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
  apply (Asymptotics.isBigO_of_le _ ?_).trans mellinStripEnvelope_isBigO
  intro x
  simpa [Real.norm_eq_abs, abs_of_nonneg (mellinStripEnvelope_nonneg x)] using
    norm_mellinSecondKernel_le_stripEnvelope ha hα even (x : ℂ) (by simp)

/-- The scale of the curve 234446.a1 satisfies the required lower bound. -/
theorem scale234446_lower : (1 / 78 : ℝ) ≤ 2 * Real.pi / Real.sqrt 234446 := by
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr
  have hroot : Real.sqrt 234446 ≤ 485 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 485)]
    norm_num
  linarith [Real.pi_gt_d2]

end

end LeftToSolve.BSD
