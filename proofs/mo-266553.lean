import OMAStatements.S_mo_266553
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Disproof of MO 266553 (dimension two cutoff free resolvent on `Ḣ^1(ℝ^2)`)

We disprove `OMA.S_mo_266553.main` by showing that in dimension `n = 2`, for every smooth
compactly supported cutoff `χ ∈ C_0^∞(ℝ^2)` (we instantiate an explicit radial bump `χ_0` with
`χ_0 = 1` on `B̄(0, 1)` and `supp χ_0 ⊆ B̄(0, 2)`) and every purely imaginary spectral parameter
`λ = i R` (`R > 0`), the cutoff free resolvent `u ↦ χ R_0(λ) (χ u)` is unbounded with respect to
the homogeneous Sobolev seminorm `‖φ‖_{Ḣ^1}^2 = ∫_{ℝ^2} |∇φ(x)|^2 dx`.

Indeed:
1. Any closed discrete pole set `P ⊂ ℂ` misses some point `z_0 = t + i (π / 2)` (`t > 0`) in the
   physical strip `physRegion 2 = {0 < Im z < π}`, where `λ_0 = exp z_0 = i exp t` satisfies
   `4π^2 ‖ξ‖^2 - λ_0^2 = 4π^2 ‖ξ‖^2 + R^2` with `R = exp t > 0`.
2. For `χ_0 ∈ C_0^∞(ℝ^2) ⊂ 𝒮(ℝ^2)`, the multiplier `(4π^2 ‖ξ‖^2 + R^2)^{-1}` has temperate
   growth, so `R_0(λ_0) χ_0 ∈ 𝒮(ℝ^2) ⊂ C^∞(ℝ^2)` and `w = χ_0 · R_0(λ_0) χ_0 ∈ C_0^∞(ℝ^2)`.
3. By Fubini's theorem, `∫ (R_0(λ_0) χ_0)(x) χ̄_0(x) dx = ∫ |χ̂_0(ξ)|^2 / (4π^2 ‖ξ‖^2 + R^2) dξ`,
   which is strictly positive because `χ̂_0(0) = ∫ χ_0 > 0`. Hence `w` is not identically zero,
   and by compact support plus the mean value theorem `‖w‖_{Ḣ^1}^2 > 0`.
4. Using `Real.smoothTransition`, the smooth logarithmic cutoffs `u_K ∈ C_0^∞(ℝ^2)` equal `1` on
   `B̄(0, 2)` (so `χ_0 u_K = χ_0` and `χ_0 R_0(λ_0)(χ_0 u_K) = w` for all `K ≥ 1`), vanish outside
   `B̄(0, 2^{K+1})`, and satisfy `|∇u_K(x)|^2 ≤ 4 M^2 / (L_K^2 ‖x‖^2)` with `L_K = 2 K log 2`.
   Covering the annulus by `K + 1` dyadic square shells yields `‖u_K‖_{Ḣ^1}^2 = O(1 / K) → 0`,
   contradicting `‖w‖_{Ḣ^1}^2 ≤ ‖T(z_0)‖^2 ‖u_K‖_{Ḣ^1}^2` for large `K`.
-/

namespace OMA.S_mo_266553.Proof

open MeasureTheory Filter Topology Real Complex
open scoped FourierTransform SchwartzMap

private abbrev R2 : Type := Rn 2

private lemma norm_sq_eq_sum_coords (x : R2) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma inner_single_eq (x : R2) (i : Fin 2) :
    inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i := by
  simp [EuclideanSpace.inner_single_right]

private lemma sum_inner_single_sq (x : R2) :
    ∑ i : Fin 2, (inner ℝ x (EuclideanSpace.single i (1 : ℝ))) ^ 2 = ‖x‖ ^ 2 := by
  simp [inner_single_eq, Fin.sum_univ_two, norm_sq_eq_sum_coords]

private lemma fderiv_ofReal_apply {f : R2 → ℝ} {x v : R2} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => (f y : ℂ)) x v = ((fderiv ℝ f x v : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun y => Complex.ofRealCLM (f y))
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have h2 := h1.fderiv
  change fderiv ℝ (fun y => Complex.ofRealCLM (f y)) x v = Complex.ofRealCLM (fderiv ℝ f x v)
  rw [h2]
  rfl

private lemma norm_fderiv_ofReal_apply {f : R2 → ℝ} {x v : R2} (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y => (f y : ℂ)) x v‖ = ‖fderiv ℝ f x v‖ := by
  rw [fderiv_ofReal_apply hf, Complex.norm_real]

private lemma not_odd_two : ¬ Odd (2 : ℕ) := by
  rintro ⟨k, hk⟩
  omega

/-- Pick a non-pole point `z_0 = t + i (π / 2)` (`t > 0`) in `physRegion 2`. -/
private lemma exists_imag_nonpole {P : Set ℂ}
    (hP : ∀ z : ℂ, ∃ r : ℝ, 0 < r ∧ (Metric.ball z r \ {z}) ∩ P = ∅) :
    ∃ t : ℝ, 0 < t ∧
      ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) ∈ physRegion 2 \ P := by
  let w : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  obtain ⟨r, hr, hball⟩ := hP w
  refine ⟨r / 2, half_pos hr, ?_, ?_⟩
  · simp only [physRegion, not_odd_two, ↓reduceIte, Set.mem_ofPred_eq]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
    constructor <;> linarith [Real.pi_pos]
  · intro hmem
    have hsub : ((r / 2 : ℝ) : ℂ) + w - w = ((r / 2 : ℝ) : ℂ) := by ring
    have hin : ((r / 2 : ℝ) : ℂ) + w ∈ Metric.ball w r \ {w} := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, hsub, Complex.norm_real, Real.norm_of_nonneg]
        · linarith
        · linarith
      · intro heq
        have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by
          have := congrArg (fun z => z - w) heq
          simpa using this
        have h0' : r / 2 = 0 := Complex.ofReal_eq_zero.mp h0
        linarith
    have hempty : ((r / 2 : ℝ) : ℂ) + w ∈ (∅ : Set ℂ) := hball ▸ ⟨hin, hmem⟩
    exact hempty

private lemma coverMap_two_imag (t : ℝ) :
    coverMap 2 ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.I * (Real.exp t : ℂ) := by
  simp only [coverMap, not_odd_two, ↓reduceIte]
  rw [Complex.exp_add, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  rw [← Complex.ofReal_exp]
  ring

private lemma denom_imag_eq (R : ℝ) (ξ : R2) :
    (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) - (Complex.I * (R : ℂ)) ^ 2) =
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2 : ℝ) : ℂ) := by
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (4 : ℂ) * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 - (Complex.I * (R : ℂ)) ^ 2
        = (4 : ℂ) * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 - Complex.I ^ 2 * (R : ℂ) ^ 2 := by ring
    _ = (4 : ℂ) * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 + (R : ℂ) ^ 2 := by rw [hI]; ring

/-- Explicit smooth compactly supported radial cutoff `χ_0` equal to `1` on `B̄(0, 1)` and
vanishing outside `B(0, 2)`. -/
private noncomputable def bumpReal (x : R2) : ℝ :=
  1 - Real.smoothTransition (‖x‖ ^ 2 - 1)

private noncomputable def bumpC (x : R2) : ℂ :=
  (bumpReal x : ℂ)

private lemma bumpReal_nonneg (x : R2) : 0 ≤ bumpReal x := by
  simp only [bumpReal, sub_nonneg]
  exact Real.smoothTransition.le_one _

private lemma bumpReal_eq_one_of_norm_le_one {x : R2} (hx : ‖x‖ ≤ 1) :
    bumpReal x = 1 := by
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  simp only [bumpReal, Real.smoothTransition.zero_of_nonpos (by linarith : ‖x‖ ^ 2 - 1 ≤ 0),
    sub_zero]

private lemma bumpReal_eq_zero_of_two_le_norm {x : R2} (hx : 2 ≤ ‖x‖) :
    bumpReal x = 0 := by
  have hsq : 1 ≤ ‖x‖ ^ 2 - 1 := by nlinarith [norm_nonneg x]
  simp only [bumpReal, Real.smoothTransition.one_of_one_le hsq, sub_self]

private lemma bumpC_eq_zero_of_two_le_norm {x : R2} (hx : 2 ≤ ‖x‖) :
    bumpC x = 0 := by
  simp [bumpC, bumpReal_eq_zero_of_two_le_norm hx]

private lemma contDiff_norm_sq_R2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 => ‖x‖ ^ 2) := by
  exact ContDiff.norm_sq ℝ contDiff_id

private lemma contDiff_bumpReal : ContDiff ℝ (⊤ : ℕ∞) bumpReal := by
  unfold bumpReal
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_norm_sq_R2.sub contDiff_const))

private lemma contDiff_bumpC : ContDiff ℝ (⊤ : ℕ∞) bumpC :=
  Complex.ofRealCLM.contDiff.comp contDiff_bumpReal

private lemma hasCompactSupport_bumpReal : HasCompactSupport bumpReal := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) 2) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  exact hx (bumpReal_eq_zero_of_two_le_norm h.le)

private lemma hasCompactSupport_bumpC : HasCompactSupport bumpC := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) 2) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  exact hx (bumpC_eq_zero_of_two_le_norm h.le)

private lemma isSmoothCompact_bumpC : IsSmoothCompact 2 bumpC :=
  ⟨contDiff_bumpC, hasCompactSupport_bumpC⟩

/-- Positive lower bound on `∫ bumpReal`. -/
private lemma integral_bumpReal_pos : 0 < ∫ x : R2, bumpReal x := by
  have hint : Integrable bumpReal :=
    contDiff_bumpReal.continuous.integrable_of_hasCompactSupport hasCompactSupport_bumpReal
  have hcont : Continuous bumpReal := contDiff_bumpReal.continuous
  have hnonneg : ∀ x, 0 ≤ bumpReal x := bumpReal_nonneg
  have hpos0 : 0 < bumpReal 0 := by
    rw [bumpReal_eq_one_of_norm_le_one (by simp)]
    norm_num
  have hne : ∫ x : R2, bumpReal x ≠ 0 := by
    intro h0
    have hae : bumpReal =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp h0
    have heq : bumpReal = 0 := hcont.ae_eq_iff_eq volume continuous_const |>.mp hae
    have := congrFun heq 0
    simp only [Pi.zero_apply] at this
    linarith
  exact lt_of_le_of_ne (integral_nonneg hnonneg) hne.symm

/-- Agreement of `fourierHat 2` with Mathlib's `Real.fourierIntegral` (`𝓕`). -/
private lemma fourierHat_eq_fourier (φ : R2 → ℂ) (ξ : R2) :
    fourierHat 2 φ ξ = 𝓕 φ ξ := by
  rw [Real.fourier_eq']
  unfold fourierHat
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Agreement of `freeResolvent 2 (I * R) φ` with inverse Fourier transform of the weighted
Fourier transform. -/
private lemma freeResolvent_imag_eq_fourierInv (R : ℝ) (φ : R2 → ℂ) (x : R2) :
    freeResolvent 2 (Complex.I * (R : ℂ)) φ x =
      𝓕⁻ (fun ξ : R2 => ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2 : ℝ)⁻¹ : ℂ) * 𝓕 φ ξ) x := by
  rw [Real.fourierInv_eq']
  unfold freeResolvent
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul, denom_imag_eq, fourierHat_eq_fourier]
  rw [show inner ℝ ξ x = inner ℝ x ξ from real_inner_comm x ξ]
  have h1 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x ξ : ℂ)) =
      Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [h1, div_eq_mul_inv, ← Complex.ofReal_inv]
  ring

/-- The real resolvent multiplier `ξ ↦ (4π^2 ‖ξ‖^2 + R^2)^{-1}` has temperate growth for `R > 0`. -/
private lemma hasTemperateGrowth_resolvent_mult_real {R : ℝ} (hR : 0 < R) :
    Function.HasTemperateGrowth (fun ξ : R2 => (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2)⁻¹) := by
  let a : ℝ := 2 * Real.pi / R
  have hscale : Function.HasTemperateGrowth (fun ξ : R2 => a • ξ) :=
    (a • ContinuousLinearMap.id ℝ R2).hasTemperateGrowth
  have hbase : Function.HasTemperateGrowth (fun η : R2 => (1 + ‖η‖ ^ 2) ^ (-1 : ℝ)) :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow R2 (-1 : ℝ)
  have hcomp : Function.HasTemperateGrowth (fun ξ : R2 => (1 + ‖a • ξ‖ ^ 2) ^ (-1 : ℝ)) :=
    hbase.comp hscale
  have hmul' : Function.HasTemperateGrowth
      (fun ξ : R2 => (R ^ 2)⁻¹ * (1 + ‖a • ξ‖ ^ 2) ^ (-1 : ℝ)) :=
    (Function.HasTemperateGrowth.const _).mul hcomp
  have heq : (fun ξ : R2 => (R ^ 2)⁻¹ * (1 + ‖a • ξ‖ ^ 2) ^ (-1 : ℝ)) =
      (fun ξ : R2 => (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2)⁻¹) := by
    ext ξ
    rw [Real.rpow_neg_one, ← mul_inv]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a), mul_pow]
    have hR2 : R ^ 2 ≠ 0 := by positivity
    simp only [a]
    field_simp [hR.ne', hR2]
    ring
  rwa [heq] at hmul'

private lemma hasTemperateGrowth_resolvent_mult_complex {R : ℝ} (hR : 0 < R) :
    Function.HasTemperateGrowth
      (fun ξ : R2 => (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) := by
  exact Complex.ofRealCLM.hasTemperateGrowth.comp (hasTemperateGrowth_resolvent_mult_real hR)

/-- The weighted Fourier transform of `bumpC` as a Schwartz function on `ℝ^2`. -/
private noncomputable def resFreqSchwartz (R : ℝ) : 𝓢(R2, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun ξ : R2 => (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2 : ℝ)⁻¹ : ℝ) : ℂ))
    (𝓕 (hasCompactSupport_bumpC.toSchwartzMap contDiff_bumpC))

private lemma resFreqSchwartz_apply {R : ℝ} (hR : 0 < R) (ξ : R2) :
    resFreqSchwartz R ξ =
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2 : ℝ)⁻¹ : ℂ) * fourierHat 2 bumpC ξ := by
  unfold resFreqSchwartz
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_resolvent_mult_complex hR)]
  simp only [smul_eq_mul, SchwartzMap.fourier_coe, fourierHat_eq_fourier, Complex.ofReal_inv]
  rfl

private lemma freeResolvent_bumpC_eq_schwartz {R : ℝ} (hR : 0 < R) (x : R2) :
    freeResolvent 2 (Complex.I * (R : ℂ)) bumpC x = (𝓕⁻ (resFreqSchwartz R)) x := by
  rw [freeResolvent_imag_eq_fourierInv, SchwartzMap.fourierInv_coe]
  refine congrFun (congrArg (fun f : R2 → ℂ => 𝓕⁻ f) ?_) x
  ext ξ
  rw [resFreqSchwartz_apply hR ξ, fourierHat_eq_fourier]

private lemma contDiff_freeResolvent_bumpC {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (freeResolvent 2 (Complex.I * (R : ℂ)) bumpC) := by
  have heq : freeResolvent 2 (Complex.I * (R : ℂ)) bumpC =
      fun x => (𝓕⁻ (resFreqSchwartz R)) x := by
    ext x
    exact freeResolvent_bumpC_eq_schwartz hR x
  rw [heq]
  exact (𝓕⁻ (resFreqSchwartz R)).smooth ⊤

private lemma isSmoothCompact_bump_res {R : ℝ} (hR : 0 < R) :
    IsSmoothCompact 2 (fun x => bumpC x * freeResolvent 2 (Complex.I * (R : ℂ)) bumpC x) := by
  refine ⟨contDiff_bumpC.mul (contDiff_freeResolvent_bumpC hR), ?_⟩
  exact hasCompactSupport_bumpC.mul_right

/-- Fubini pairing identity:
`∫_x (R_0(iR) χ_0)(x) χ̄_0(x) dx = ∫_ξ |χ̂_0(ξ)|^2 / (4π^2 ‖ξ‖^2 + R^2) dξ`. -/
private lemma resolvent_pairing_eq {R : ℝ} (hR : 0 < R) :
    ∫ x : R2, freeResolvent 2 (Complex.I * (R : ℂ)) bumpC x * (bumpReal x : ℂ) =
      ∫ ξ : R2,
        (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2 : ℝ)⁻¹ * ‖fourierHat 2 bumpC ξ‖ ^ 2 : ℝ) : ℂ) := by
  let g : R2 → ℂ := fun ξ => resFreqSchwartz R ξ
  have hg_int : Integrable g := (resFreqSchwartz R).integrable
  have hb_int : Integrable bumpReal :=
    contDiff_bumpReal.continuous.integrable_of_hasCompactSupport hasCompactSupport_bumpReal
  have hbC_int : Integrable (fun x : R2 => (bumpReal x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hb_int
  let F : R2 → R2 → ℂ := fun x ξ =>
    Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x ξ : ℂ)) * g ξ * (bumpReal x : ℂ)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F
      refine Continuous.mul (Continuous.mul ?_ ?_) ?_
      · refine Complex.continuous_exp.comp (Continuous.mul continuous_const ?_)
        exact Complex.continuous_ofReal.comp
          (continuous_inner.comp (continuous_fst.prodMk continuous_snd))
      · exact (resFreqSchwartz R).continuous.comp continuous_snd
      · exact Complex.continuous_ofReal.comp (contDiff_bumpReal.continuous.comp continuous_fst)
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hbound : Integrable (fun p : R2 × R2 => ‖(bumpReal p.1 : ℂ)‖ * ‖g p.2‖)
        (volume.prod volume) :=
      hbC_int.norm.mul_prod hg_int.norm
    refine hbound.mono' hF_meas (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, F, norm_mul]
    have hexp : ‖Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ p.1 p.2 : ℂ))‖ = 1 := by
      have hre : ((2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ p.1 p.2 : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [hexp, one_mul, mul_comm]
  have hlhs : ∫ x : R2, freeResolvent 2 (Complex.I * (R : ℂ)) bumpC x * (bumpReal x : ℂ) =
      ∫ x : R2, ∫ ξ : R2, F x ξ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [freeResolvent, F]
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [g, resFreqSchwartz_apply hR ξ, denom_imag_eq]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    ring
  rw [hlhs, integral_integral_swap hF_int]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hinner : ∫ x : R2, F x ξ =
      g ξ * ∫ x : R2,
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x ξ : ℂ)) * (bumpReal x : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp [F]
    ring
  rw [hinner]
  have hconj : ∫ x : R2,
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x ξ : ℂ)) * (bumpReal x : ℂ) =
      starRingEnd ℂ (fourierHat 2 bumpC ξ) := by
    unfold fourierHat bumpC
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj]
  simp only [g, resFreqSchwartz_apply hR ξ]
  have hsq : fourierHat 2 bumpC ξ * starRingEnd ℂ (fourierHat 2 bumpC ξ) =
      ((‖fourierHat 2 bumpC ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc, hsq]
  push_cast
  rfl

/-- The pairing integral `∫ (R_0(iR) χ_0)(x) χ_0(x) dx` is nonzero (strictly positive real part). -/
private lemma resolvent_pairing_ne_zero {R : ℝ} (hR : 0 < R) :
    ∫ x : R2, freeResolvent 2 (Complex.I * (R : ℂ)) bumpC x * (bumpReal x : ℂ) ≠ 0 := by
  rw [resolvent_pairing_eq hR]
  let h : R2 → ℝ := fun ξ =>
    (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2)⁻¹ * ‖fourierHat 2 bumpC ξ‖ ^ 2
  have heq : (∫ ξ : R2, ((h ξ : ℝ) : ℂ)) = ((∫ ξ : R2, h ξ : ℝ) : ℂ) :=
    integral_ofReal
  rw [heq]
  intro h0
  have h0r : ∫ ξ : R2, h ξ = 0 := Complex.ofReal_eq_zero.mp h0
  have hhat_cont : Continuous (fourierHat 2 bumpC) := by
    have : fourierHat 2 bumpC =
        fun ξ => (𝓕 (hasCompactSupport_bumpC.toSchwartzMap contDiff_bumpC)) ξ := by
      ext ξ
      rw [SchwartzMap.fourier_coe, fourierHat_eq_fourier]
      rfl
    rw [this]
    exact (𝓕 (hasCompactSupport_bumpC.toSchwartzMap contDiff_bumpC)).continuous
  have hcont : Continuous h := by
    refine Continuous.mul ?_ (hhat_cont.norm.pow 2)
    refine Continuous.inv₀ ?_ (fun ξ => by positivity)
    exact (continuous_const.mul (continuous_norm.pow 2)).add continuous_const
  have hnonneg : ∀ ξ : R2, 0 ≤ h ξ := fun ξ => by
    dsimp [h]
    positivity
  have hhat_int : Integrable (fun ξ : R2 => ‖fourierHat 2 bumpC ξ‖) := by
    have : (fun ξ : R2 => ‖fourierHat 2 bumpC ξ‖) =
        fun ξ => ‖(𝓕 (hasCompactSupport_bumpC.toSchwartzMap contDiff_bumpC)) ξ‖ := by
      ext ξ
      rw [SchwartzMap.fourier_coe, fourierHat_eq_fourier]
      rfl
    rw [this]
    exact (𝓕 (hasCompactSupport_bumpC.toSchwartzMap contDiff_bumpC)).integrable.norm
  have hhat_bdd : ∃ B : ℝ, ∀ ξ : R2, ‖fourierHat 2 bumpC ξ‖ ≤ B := by
    refine ⟨∫ y : R2, ‖bumpC y‖, fun ξ => ?_⟩
    unfold fourierHat
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [norm_mul]
    have hexp : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ y ξ : ℂ))‖ = 1 := by
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ y ξ : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [hexp, one_mul]
  obtain ⟨B, hB⟩ := hhat_bdd
  have hint : Integrable h := by
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
    have hdom : Integrable (fun ξ : R2 => (R ^ 2)⁻¹ * B * ‖fourierHat 2 bumpC ξ‖) :=
      hhat_int.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (hnonneg ξ)]
    dsimp [h]
    have hinv : (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2)⁻¹ ≤ (R ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi])
    have hsq : ‖fourierHat 2 bumpC ξ‖ ^ 2 ≤ B * ‖fourierHat 2 bumpC ξ‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)
    calc
      (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2)⁻¹ * ‖fourierHat 2 bumpC ξ‖ ^ 2
          ≤ (R ^ 2)⁻¹ * (B * ‖fourierHat 2 bumpC ξ‖) :=
            mul_le_mul hinv hsq (by positivity) (by positivity)
      _ = (R ^ 2)⁻¹ * B * ‖fourierHat 2 bumpC ξ‖ := by ring
  have hae : h =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp h0r
  have hz : h = 0 := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  have hz0 : h 0 = 0 := congrFun hz 0
  have hhat0 : fourierHat 2 bumpC 0 = ((∫ y : R2, bumpReal y : ℝ) : ℂ) := by
    unfold fourierHat bumpC
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    exact integral_ofReal
  have hpos : 0 < h 0 := by
    dsimp [h]
    rw [hhat0, Complex.norm_real, Real.norm_of_nonneg integral_bumpReal_pos.le]
    have := integral_bumpReal_pos
    positivity
  linarith

/-- Therefore `w = χ_0 · R_0(iR) χ_0` has strictly positive `Ḣ^1(ℝ^2)` norm squared. -/
private lemma dotH1NormSq_bump_res_pos {R : ℝ} (hR : 0 < R) :
    0 < dotH1NormSq 2
      (fun x => bumpC x * freeResolvent 2 (Complex.I * (R : ℂ)) bumpC x) := by
  let w : R2 → ℂ := fun x => bumpC x * freeResolvent 2 (Complex.I * (R : ℂ)) bumpC x
  have hw_sc : IsSmoothCompact 2 w := isSmoothCompact_bump_res hR
  let g : R2 → ℝ := fun x => ∑ i : Fin 2, ‖fderiv ℝ w x (EuclideanSpace.single i 1)‖ ^ 2
  have hg_cont : Continuous g := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((hw_sc.1.continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) 3) ?_
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    have hev : w =ᶠ[𝓝 x] 0 := by
      refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
        (show x ∈ Metric.ball x 1 from Metric.mem_ball_self zero_lt_one)) ?_
      intro y hy
      have hyn : 2 ≤ ‖y‖ := by
        have hd : ‖x - y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm'] using hy
        have := norm_sub_norm_le x y
        linarith
      simp [w, bumpC_eq_zero_of_two_le_norm hyn]
    have hfd : fderiv ℝ w x = 0 := by
      rw [hev.fderiv_eq]
      simp
    apply hx
    simp [g, hfd]
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hne : ∫ x : R2, g x ≠ 0 := by
    intro h0
    have hae : g =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp h0
    have hgz : g = 0 := (hg_cont.ae_eq_iff_eq volume continuous_const).mp hae
    have hfd0 : ∀ x : R2, fderiv ℝ w x = 0 := by
      intro x
      have hx0 : ∑ i : Fin 2, ‖fderiv ℝ w x (EuclideanSpace.single i 1)‖ ^ 2 = 0 :=
        congrFun hgz x
      have hcoord : ∀ i : Fin 2, fderiv ℝ w x (EuclideanSpace.single i 1) = 0 := by
        intro i
        have hle : ‖fderiv ℝ w x (EuclideanSpace.single i 1)‖ ^ 2 ≤ 0 := by
          rw [← hx0]
          exact Finset.single_le_sum
            (f := fun j : Fin 2 => ‖fderiv ℝ w x (EuclideanSpace.single j 1)‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hsq0 : ‖fderiv ℝ w x (EuclideanSpace.single i 1)‖ ^ 2 = 0 :=
          le_antisymm hle (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      ext v
      have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
          v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
        ext j
        fin_cases j <;> simp
      rw [hv, map_add, map_smul, map_smul, hcoord 0, hcoord 1]
      simp
    have hw_const : ∀ x y : R2, w x = w y := fun x y =>
      is_const_of_fderiv_eq_zero (hw_sc.1.differentiable (by simp)) hfd0 x y
    let y0 : R2 := (3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    have hy0_norm : ‖y0‖ = 3 := by
      simp [y0, norm_smul]
    have hwy0 : w y0 = 0 := by
      simp [w, bumpC_eq_zero_of_two_le_norm (by linarith : 2 ≤ ‖y0‖)]
    have hw0 : ∀ x : R2, w x = 0 := fun x => (hw_const x y0).trans hwy0
    apply resolvent_pairing_ne_zero hR
    have hprod0 : ∀ x : R2,
        freeResolvent 2 (Complex.I * (R : ℂ)) bumpC x * (bumpReal x : ℂ) = 0 := by
      intro x
      by_cases hb : bumpReal x = 0
      · simp [hb]
      · have hbc : bumpC x ≠ 0 := by
          simpa [bumpC, Complex.ofReal_eq_zero] using hb
        have hwx := hw0 x
        dsimp [w] at hwx
        have hrx : freeResolvent 2 (Complex.I * (R : ℂ)) bumpC x = 0 :=
          (mul_eq_zero.mp hwx).resolve_left hbc
        simp [hrx]
    simp [hprod0]
  exact lt_of_le_of_ne (integral_nonneg hg_nonneg) hne.symm

/-- Uniform bound on `|deriv Real.smoothTransition t|`. -/
private lemma exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M := by
  let f : ℝ → ℝ := fun t => ‖deriv Real.smoothTransition t‖
  have hf_cont : Continuous f :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).norm
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) ?_
    intro t ht
    simp only [Function.mem_support, ne_eq, f, norm_eq_zero] at ht
    by_contra hmem
    simp only [Set.mem_Icc, not_and_or, not_le] at hmem
    rcases hmem with hlt | hgt
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] 0 := by
        refine Filter.mem_of_superset (isOpen_Iio.mem_nhds (by linarith : t < 0)) ?_
        intro s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      exact ht (by rw [hev.deriv_eq]; simp)
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] 1 := by
        refine Filter.mem_of_superset (isOpen_Ioi.mem_nhds (by linarith : 1 < t)) ?_
        intro s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      exact ht (by rw [hev.deriv_eq]; simp)
  obtain ⟨t0, ht0⟩ := hf_cont.exists_forall_ge_of_hasCompactSupport hf_supp
  exact ⟨f t0, norm_nonneg _, ht0⟩

/-- Smooth logarithmic cutoff equal to `1` on `B̄(0, 2)` and `0` outside `B(0, 2^{K+1})`. -/
private noncomputable def logCutoffReal (K : ℕ) (x : R2) : ℝ :=
  if x = 0 then 1
  else 1 - Real.smoothTransition
    ((Real.log (‖x‖ ^ 2) - Real.log 4) / (2 * (K : ℝ) * Real.log 2))

private noncomputable def logCutoffC (K : ℕ) (x : R2) : ℂ :=
  (logCutoffReal K x : ℂ)

private lemma logCutoff_L_pos {K : ℕ} (hK : 1 ≤ K) :
    0 < 2 * (K : ℝ) * Real.log 2 := by
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private lemma logCutoffReal_eq_one_of_norm_le_two {K : ℕ} (hK : 1 ≤ K) {x : R2}
    (hx : ‖x‖ ≤ 2) : logCutoffReal K x = 1 := by
  unfold logCutoffReal
  split_ifs with h0
  · rfl
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hle4 : ‖x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
    have hlog : Real.log (‖x‖ ^ 2) ≤ Real.log 4 := Real.log_le_log hpos hle4
    have hdiv : (Real.log (‖x‖ ^ 2) - Real.log 4) / (2 * (K : ℝ) * Real.log 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog) (logCutoff_L_pos hK).le
    rw [Real.smoothTransition.zero_of_nonpos hdiv, sub_zero]

private lemma logCutoffReal_eq_zero_of_pow_le_norm {K : ℕ} (hK : 1 ≤ K) {x : R2}
    (hx : (2 : ℝ) ^ (K + 1) ≤ ‖x‖) : logCutoffReal K x = 0 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
  have hxne : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hpow_pos hx)
  unfold logCutoffReal
  rw [if_neg hxne]
  have hsq : 4 * (2 : ℝ) ^ (2 * K) ≤ ‖x‖ ^ 2 := by
    have h1 : ((2 : ℝ) ^ (K + 1)) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
    have h2 : ((2 : ℝ) ^ (K + 1)) ^ 2 = 4 * (2 : ℝ) ^ (2 * K) := by
      rw [← pow_mul]
      have : (K + 1) * 2 = 2 * K + 2 := by ring
      rw [this, pow_add]
      norm_num
      ring
    linarith
  have hlog : Real.log 4 + 2 * (K : ℝ) * Real.log 2 ≤ Real.log (‖x‖ ^ 2) := by
    have h1 : Real.log (4 * (2 : ℝ) ^ (2 * K)) ≤ Real.log (‖x‖ ^ 2) :=
      Real.log_le_log (by positivity) hsq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    linarith
  have hL : 0 < 2 * (K : ℝ) * Real.log 2 := logCutoff_L_pos hK
  have hdiv : 1 ≤ (Real.log (‖x‖ ^ 2) - Real.log 4) / (2 * (K : ℝ) * Real.log 2) := by
    rw [le_div_iff₀ hL]
    linarith
  rw [Real.smoothTransition.one_of_one_le hdiv, sub_self]

private lemma contDiff_logCutoffReal {K : ℕ} (hK : 1 ≤ K) :
    ContDiff ℝ (⊤ : ℕ∞) (logCutoffReal K) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 2
  · have hev : logCutoffReal K =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Metric.ball (0 : R2) 2, Metric.isOpen_ball.mem_nhds ?_, fun y hy => ?_⟩
      · rwa [Metric.mem_ball, dist_zero_right]
      · exact logCutoffReal_eq_one_of_norm_le_two hK
          (by rwa [Metric.mem_ball, dist_zero_right] at hy : ‖y‖ < 2).le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hx
    have hxne : x ≠ 0 := norm_pos_iff.mp (by linarith)
    let L : ℝ := 2 * (K : ℝ) * Real.log 2
    have hev : logCutoffReal K =ᶠ[𝓝 x]
        fun y => 1 - Real.smoothTransition ((Real.log (‖y‖ ^ 2) - Real.log 4) / L) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨{y : R2 | y ≠ 0}, isOpen_ne.mem_nhds hxne, fun y hy => ?_⟩
      dsimp only [logCutoffReal, L]
      exact if_neg hy
    have hns : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : R2 => ‖y‖ ^ 2) x :=
      contDiff_norm_sq_R2.contDiffAt
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : R2 => Real.log (‖y‖ ^ 2)) x :=
      hns.log (by positivity : ‖x‖ ^ 2 ≠ 0)
    have harg : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y : R2 => (Real.log (‖y‖ ^ 2) - Real.log 4) / L) x :=
      (hlog.sub contDiffAt_const).div_const L
    exact (contDiffAt_const.sub
      (Real.smoothTransition.contDiff.contDiffAt.comp x harg)).congr_of_eventuallyEq hev

private lemma isSmoothCompact_logCutoffC {K : ℕ} (hK : 1 ≤ K) :
    IsSmoothCompact 2 (logCutoffC K) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (contDiff_logCutoffReal hK), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : R2) ((2 : ℝ) ^ (K + 1))) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq, logCutoffC, Complex.ofReal_eq_zero] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  exact hx (logCutoffReal_eq_zero_of_pow_le_norm hK h.le)

private lemma bumpC_mul_logCutoffC {K : ℕ} (hK : 1 ≤ K) (x : R2) :
    bumpC x * logCutoffC K x = bumpC x := by
  by_cases hx : ‖x‖ ≤ 2
  · simp [logCutoffC, logCutoffReal_eq_one_of_norm_le_two hK hx]
  · push Not at hx
    simp [bumpC_eq_zero_of_two_le_norm hx.le]

/-- Pointwise gradient-squared formula for `logCutoffC K` at `x ≠ 0`. -/
private lemma grad_sq_logCutoffC_le {K : ℕ} (hK : 1 ≤ K) {M : ℝ}
    (hM : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M) {x : R2} (hx : x ≠ 0) :
    ∑ i : Fin 2, ‖fderiv ℝ (logCutoffC K) x (EuclideanSpace.single i 1)‖ ^ 2 ≤
      4 * M ^ 2 / ((2 * (K : ℝ) * Real.log 2) ^ 2 * ‖x‖ ^ 2) := by
  let L : ℝ := 2 * (K : ℝ) * Real.log 2
  have hL : 0 < L := logCutoff_L_pos hK
  have hns_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  let t : ℝ := (Real.log (‖x‖ ^ 2) - Real.log 4) / L
  let d : ℝ := deriv Real.smoothTransition t
  let g : R2 → ℝ := fun y => 1 - Real.smoothTransition ((Real.log (‖y‖ ^ 2) - Real.log 4) / L)
  have hev : logCutoffReal K =ᶠ[𝓝 x] g := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨{y : R2 | y ≠ 0}, isOpen_ne.mem_nhds hx, fun y hy => ?_⟩
    dsimp only [logCutoffReal, g, L]
    exact if_neg hy
  have hfd_ns : HasFDerivAt (fun y : R2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hd_log : HasDerivAt Real.log (‖x‖ ^ 2)⁻¹ (‖x‖ ^ 2) :=
    Real.hasDerivAt_log hns_pos.ne'
  have hd_aff : HasDerivAt (fun s : ℝ => (s - Real.log 4) / L) L⁻¹ (Real.log (‖x‖ ^ 2)) := by
    have h := ((hasDerivAt_id (Real.log (‖x‖ ^ 2))).sub_const (Real.log 4)).div_const L
    rwa [one_div] at h
  have hd_st : HasDerivAt (fun s : ℝ => 1 - Real.smoothTransition s) (-d) t := by
    have hst : HasDerivAt Real.smoothTransition d t :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) t).hasDerivAt
    simpa only [zero_sub] using hst.const_sub 1
  let hfun : ℝ → ℝ := fun u => 1 - Real.smoothTransition ((Real.log u - Real.log 4) / L)
  have hd_comp : HasDerivAt hfun ((-d * L⁻¹) * (‖x‖ ^ 2)⁻¹) (‖x‖ ^ 2) :=
    (hd_st.comp (Real.log (‖x‖ ^ 2)) hd_aff).comp (‖x‖ ^ 2) hd_log
  have hfd_g0 := hd_comp.comp_hasFDerivAt x hfd_ns
  have hfd_g' : HasFDerivAt g ((-d * (L⁻¹ * (‖x‖ ^ 2)⁻¹)) • ((2 : ℝ) • innerSL ℝ x)) x := by
    change HasFDerivAt (hfun ∘ fun y : R2 => ‖y‖ ^ 2) _ x
    rw [← mul_assoc]
    exact hfd_g0
  have hfd_eq : fderiv ℝ (logCutoffReal K) x =
      (-d * (L⁻¹ * (‖x‖ ^ 2)⁻¹)) • ((2 : ℝ) • innerSL ℝ x) := by
    rw [hev.fderiv_eq, hfd_g'.fderiv]
  have hdiff : DifferentiableAt ℝ (logCutoffReal K) x :=
    (contDiff_logCutoffReal hK).differentiable (by simp) x
  have hterm : ∀ i : Fin 2,
      ‖fderiv ℝ (logCutoffC K) x (EuclideanSpace.single i 1)‖ ^ 2 =
        (4 * d ^ 2 / (L ^ 2 * (‖x‖ ^ 2) ^ 2)) *
          (inner ℝ x (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
    intro i
    rw [show logCutoffC K = fun y => (logCutoffReal K y : ℂ) from rfl,
      norm_fderiv_ofReal_apply hdiff, hfd_eq]
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      Real.norm_eq_abs, sq_abs]
    field_simp [hL.ne', hns_pos.ne']
    ring
  calc
    ∑ i : Fin 2, ‖fderiv ℝ (logCutoffC K) x (EuclideanSpace.single i 1)‖ ^ 2
        = ∑ i : Fin 2, (4 * d ^ 2 / (L ^ 2 * (‖x‖ ^ 2) ^ 2)) *
            (inner ℝ x (EuclideanSpace.single i (1 : ℝ))) ^ 2 :=
          Finset.sum_congr rfl fun i _ => hterm i
    _ = (4 * d ^ 2 / (L ^ 2 * (‖x‖ ^ 2) ^ 2)) *
          ∑ i : Fin 2, (inner ℝ x (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
          rw [← Finset.mul_sum]
    _ = (4 * d ^ 2 / (L ^ 2 * (‖x‖ ^ 2) ^ 2)) * ‖x‖ ^ 2 := by
          rw [sum_inner_single_sq]
    _ = 4 * d ^ 2 / (L ^ 2 * ‖x‖ ^ 2) := by
          field_simp [hL.ne', hns_pos.ne']
    _ ≤ 4 * M ^ 2 / (L ^ 2 * ‖x‖ ^ 2) := by
          have hd2 : d ^ 2 ≤ M ^ 2 := by
            have := hM t
            rw [Real.norm_eq_abs] at this
            nlinarith [abs_nonneg d, sq_abs d]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private def closedBox (r : ℝ) : Set R2 :=
  {x : R2 | ∀ i : Fin 2, x i ∈ Set.Icc (-r) r}

private def openBox (r : ℝ) : Set R2 :=
  {x : R2 | ∀ i : Fin 2, x i ∈ Set.Ioo (-r) r}

private def dyadicShell (k : ℕ) : Set R2 :=
  closedBox ((2 : ℝ) ^ (k + 1)) \ openBox ((2 : ℝ) ^ k)

private lemma measurableSet_closedBox (r : ℝ) : MeasurableSet (closedBox r) := by
  have heq : closedBox r = ⋂ i : Fin 2, (fun x : R2 => x i) ⁻¹' Set.Icc (-r) r := by
    ext x; simp [closedBox]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma measurableSet_openBox (r : ℝ) : MeasurableSet (openBox r) := by
  have heq : openBox r = ⋂ i : Fin 2, (fun x : R2 => x i) ⁻¹' Set.Ioo (-r) r := by
    ext x; simp [openBox]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ioo.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma measurableSet_dyadicShell (k : ℕ) : MeasurableSet (dyadicShell k) :=
  (measurableSet_closedBox _).diff (measurableSet_openBox _)

private lemma volume_closedBox_le {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBox r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  have hpre : closedBox r =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        Set.univ.pi (fun _ : Fin 2 => Set.Icc (-r) r) := by
    ext x
    simp only [closedBox, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 2 => Set.Icc (-r) r) ≤ ENNReal.ofReal (4 * r ^ 2)
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, Fin.prod_univ_two, sub_neg_eq_add]
  rw [← ENNReal.ofReal_mul (by linarith)]
  apply le_of_eq
  congr 1
  ring

private lemma norm_sq_ge_of_mem_dyadicShell {k : ℕ} {x : R2} (hx : x ∈ dyadicShell k) :
    (4 : ℝ) ^ k ≤ ‖x‖ ^ 2 := by
  have hnot : ¬ ∀ i : Fin 2, x i ∈ Set.Ioo (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k) := hx.2
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have habs : (2 : ℝ) ^ k ≤ |x i| := by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hi
    rcases hi with h | h
    · rw [abs_of_nonpos (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity])]
      linarith
    · rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity])]
      exact h
  have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ (x i) ^ 2 := by
    rw [← sq_abs (x i)]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4, norm_sq_eq_sum_coords]
  fin_cases i
  · dsimp only [Fin.zero_eta] at hsq; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · dsimp only [Fin.mk_one] at hsq; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma annulus_subset_union_shells {K : ℕ} {x : R2}
    (hlo : 2 ≤ ‖x‖) (hhi : ‖x‖ ≤ (2 : ℝ) ^ (K + 1)) :
    x ∈ ⋃ k ∈ Finset.range (K + 1), dyadicShell k := by
  let m : ℝ := max |x 0| |x 1|
  have hm_hi : m ≤ (2 : ℝ) ^ (K + 1) := by
    refine max_le ?_ ?_
    · have : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sq_eq_sum_coords]; linarith [sq_nonneg (x 1)]
      rw [← sq_abs (x 0)] at this
      nlinarith [abs_nonneg (x 0), norm_nonneg x]
    · have : (x 1) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sq_eq_sum_coords]; linarith [sq_nonneg (x 0)]
      rw [← sq_abs (x 1)] at this
      nlinarith [abs_nonneg (x 1), norm_nonneg x]
  have hm_lo : 1 ≤ m := by
    have h1 : 4 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [← norm_sq_eq_sum_coords]; nlinarith
    have h2 : (x 0) ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs (x 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have h3 : (x 1) ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs (x 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    have hm0 : 0 ≤ m := le_trans (abs_nonneg (x 0)) (le_max_left _ _)
    nlinarith
  have hex : ∀ N : ℕ, m ≤ (2 : ℝ) ^ (N + 1) →
      ∃ k ∈ Finset.range (N + 1), (2 : ℝ) ^ k ≤ m ∧ m ≤ (2 : ℝ) ^ (k + 1) := by
    intro N
    induction N with
    | zero =>
      intro h0
      exact ⟨0, by simp, by simpa using hm_lo, by simpa using h0⟩
    | succ n ih =>
      intro hs
      by_cases h : m ≤ (2 : ℝ) ^ (n + 1)
      · obtain ⟨k, hk, h1, h2⟩ := ih h
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), h1, h2⟩
      · push Not at h
        exact ⟨n + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), h.le, hs⟩
  obtain ⟨k, hk, hk1, hk2⟩ := hex K hm_hi
  refine Set.mem_biUnion hk ⟨?_, ?_⟩
  · intro i
    have hi : |x i| ≤ m := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact abs_le.mp (hi.trans hk2)
  · intro hopen
    have h0 : |x 0| < (2 : ℝ) ^ k := abs_lt.mpr (hopen 0)
    have h1 : |x 1| < (2 : ℝ) ^ k := abs_lt.mpr (hopen 1)
    have : m < (2 : ℝ) ^ k := max_lt h0 h1
    linarith

/-- Quantitative `Ḣ^1(ℝ^2)` decay bound for the logarithmic cutoffs `logCutoffC K`. -/
private lemma dotH1NormSq_logCutoffC_le {K : ℕ} (hK : 1 ≤ K) {M : ℝ}
    (hM : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M) :
    dotH1NormSq 2 (logCutoffC K) ≤
      16 * M ^ 2 * ((K : ℝ) + 1) / ((K : ℝ) ^ 2 * (Real.log 2) ^ 2) := by
  let L : ℝ := 2 * (K : ℝ) * Real.log 2
  have hL : 0 < L := logCutoff_L_pos hK
  let g : R2 → ℝ := fun x =>
    ∑ i : Fin 2, ‖fderiv ℝ (logCutoffC K) x (EuclideanSpace.single i 1)‖ ^ 2
  have hu_sc : IsSmoothCompact 2 (logCutoffC K) := isSmoothCompact_logCutoffC hK
  have hg_cont : Continuous g := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((hu_sc.1.continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hg_zero_out : ∀ x : R2, x ∉ ⋃ k ∈ Finset.range (K + 1), dyadicShell k → g x = 0 := by
    intro x hx
    have hnot : ¬ (2 ≤ ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (K + 1)) := fun h =>
      hx (annulus_subset_union_shells h.1 h.2)
    push Not at hnot
    by_cases hlt : ‖x‖ < 2
    · have hev : logCutoffC K =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        refine ⟨Metric.ball (0 : R2) 2, Metric.isOpen_ball.mem_nhds ?_, fun y hy => ?_⟩
        · rwa [Metric.mem_ball, dist_zero_right]
        · simp only [logCutoffC,
            logCutoffReal_eq_one_of_norm_le_two hK
              (by rwa [Metric.mem_ball, dist_zero_right] at hy : ‖y‖ < 2).le,
            Complex.ofReal_one]
      have hfd : fderiv ℝ (logCutoffC K) x = 0 := by rw [hev.fderiv_eq]; simp
      simp [g, hfd]
    · push Not at hlt
      have hgt : (2 : ℝ) ^ (K + 1) < ‖x‖ := hnot hlt
      have hev : logCutoffC K =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
        let ε : ℝ := ‖x‖ - (2 : ℝ) ^ (K + 1)
        rw [Filter.eventuallyEq_iff_exists_mem]
        refine ⟨Metric.ball x ε, Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by linarith : 0 < ε)), fun y hy => ?_⟩
        have hd : ‖x - y‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm'] at hy
        have hyn : (2 : ℝ) ^ (K + 1) ≤ ‖y‖ := by linarith [norm_sub_norm_le x y]
        simp only [logCutoffC, logCutoffReal_eq_zero_of_pow_le_norm hK hyn, Complex.ofReal_zero]
      have hfd : fderiv ℝ (logCutoffC K) x = 0 := by rw [hev.fderiv_eq]; simp
      simp [g, hfd]
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : R2) ((2 : ℝ) ^ (K + 2))) ?_
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    apply hx
    apply hg_zero_out
    intro hmem
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨k, hk, hxs⟩ := hmem
    have hkb : k + 1 ≤ K + 1 := Finset.mem_range.mp hk
    have h0 : |x 0| ≤ (2 : ℝ) ^ (K + 1) :=
      (abs_le.mpr (hxs.1 0)).trans (pow_le_pow_right₀ (by norm_num) hkb)
    have h1 : |x 1| ≤ (2 : ℝ) ^ (K + 1) :=
      (abs_le.mpr (hxs.1 1)).trans (pow_le_pow_right₀ (by norm_num) hkb)
    have hsq : ‖x‖ ^ 2 ≤ 2 * ((2 : ℝ) ^ (K + 1)) ^ 2 := by
      rw [norm_sq_eq_sum_coords, ← sq_abs (x 0), ← sq_abs (x 1)]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    have hbig : ((2 : ℝ) ^ (K + 2)) ^ 2 ≤ ‖x‖ ^ 2 := by
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (K + 2) := by positivity
      nlinarith [norm_nonneg x]
    have hpow : ((2 : ℝ) ^ (K + 2)) ^ 2 = 4 * ((2 : ℝ) ^ (K + 1)) ^ 2 := by
      rw [pow_succ (2 : ℝ) (K + 1)]; ring
    nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ (K + 1)) ^ 2 by positivity]
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  let U : Set R2 := ⋃ k ∈ Finset.range (K + 1), dyadicShell k
  have hdot_eq : dotH1NormSq 2 (logCutoffC K) = ∫ x in U, g x := by
    change ∫ x : R2, g x = ∫ x in U, g x
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero_out]
  rw [hdot_eq]
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun k _ => measurableSet_dyadicShell k
  have hsum_le : ∫ x in U, g x ≤ ∑ k ∈ Finset.range (K + 1), ∫ x in dyadicShell k, g x := by
    rw [← integral_indicator hU_meas]
    have hterm_eq : ∀ k ∈ Finset.range (K + 1),
        ∫ x in dyadicShell k, g x = ∫ x, (dyadicShell k).indicator g x :=
      fun k _ => (integral_indicator (measurableSet_dyadicShell k)).symm
    rw [Finset.sum_congr rfl hterm_eq, ← integral_finsetSum]
    · refine integral_mono (hg_int.indicator hU_meas)
        (integrable_finsetSum _ fun k _ => hg_int.indicator (measurableSet_dyadicShell k)) ?_
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
        calc
          g x = (dyadicShell k).indicator g x := (Set.indicator_of_mem hxk g).symm
          _ ≤ ∑ j ∈ Finset.range (K + 1), (dyadicShell j).indicator g x :=
            Finset.single_le_sum
              (f := fun j => (dyadicShell j).indicator g x)
              (fun j _ => Set.indicator_nonneg (fun y _ => hg_nonneg y) x) hk
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun y _ => hg_nonneg y) x
    · exact fun k _ => hg_int.indicator (measurableSet_dyadicShell k)
  have hshell_le : ∀ k ∈ Finset.range (K + 1),
      ∫ x in dyadicShell k, g x ≤ 64 * M ^ 2 / L ^ 2 := by
    intro k _
    let Ck : ℝ := 4 * M ^ 2 / (L ^ 2 * (4 : ℝ) ^ k)
    have hvol_le : volume (dyadicShell k) ≤ ENNReal.ofReal (16 * (4 : ℝ) ^ k) := by
      calc
        volume (dyadicShell k) ≤ volume (closedBox ((2 : ℝ) ^ (k + 1))) :=
          measure_mono Set.sdiff_subset
        _ ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ (k + 1)) ^ 2) :=
          volume_closedBox_le (by positivity)
        _ = ENNReal.ofReal (16 * (4 : ℝ) ^ k) := by
          congr 1
          have hpow2 : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (4 : ℝ) ^ k := by
            rw [pow_succ (2 : ℝ) k, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
            norm_num
            ring
          linarith
    have hvol_fin : volume (dyadicShell k) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top)
    have hpt : ∀ x ∈ dyadicShell k, g x ≤ Ck := by
      intro x hx
      have h4k : (4 : ℝ) ^ k ≤ ‖x‖ ^ 2 := norm_sq_ge_of_mem_dyadicShell hx
      have hxne : x ≠ 0 := norm_pos_iff.mp (by
        have : (0 : ℝ) < ‖x‖ ^ 2 := lt_of_lt_of_le (by positivity) h4k
        nlinarith [norm_nonneg x])
      exact (grad_sq_logCutoffC_le hK hM hxne).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left h4k (by positivity)))
    have hle1 : ∫ x in dyadicShell k, g x ≤ ∫ _ in dyadicShell k, Ck :=
      setIntegral_mono_on hg_int.integrableOn (integrableOn_const hvol_fin)
        (measurableSet_dyadicShell k) hpt
    rw [setIntegral_const, smul_eq_mul] at hle1
    have hreal_vol : (volume (dyadicShell k)).toReal ≤ 16 * (4 : ℝ) ^ k := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    calc
      ∫ x in dyadicShell k, g x ≤ (volume (dyadicShell k)).toReal * Ck := hle1
      _ ≤ (16 * (4 : ℝ) ^ k) * Ck :=
        mul_le_mul_of_nonneg_right hreal_vol (by positivity)
      _ = 64 * M ^ 2 / L ^ 2 := by
        dsimp [Ck]
        field_simp [hL.ne', show (4 : ℝ) ^ k ≠ 0 by positivity]
        ring
  calc
    ∫ x in U, g x ≤ ∑ k ∈ Finset.range (K + 1), ∫ x in dyadicShell k, g x := hsum_le
    _ ≤ ∑ _k ∈ Finset.range (K + 1), (64 * M ^ 2 / L ^ 2) := Finset.sum_le_sum hshell_le
    _ = ((K : ℝ) + 1) * (64 * M ^ 2 / L ^ 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl
    _ = 16 * M ^ 2 * ((K : ℝ) + 1) / ((K : ℝ) ^ 2 * (Real.log 2) ^ 2) := by
      dsimp [L]
      have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hK', hl2]
      ring

/-- Core obstruction in dimension two: `bumpC` has no bounded cutoff free resolvent on `Ḣ^1(ℝ^2)`
at any purely imaginary spectral parameter `i R` (`R > 0`). -/
private lemma not_bounded_cutoffResolvent_two_imag {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) :
    ¬ ∀ u : R2 → ℂ, IsSmoothCompact 2 u →
        dotH1NormSq 2 (cutoffResolvent 2 bumpC (Complex.I * (R : ℂ)) u) ≤
          C * dotH1NormSq 2 u := by
  intro hbd
  let w : R2 → ℂ := fun x => bumpC x * freeResolvent 2 (Complex.I * (R : ℂ)) bumpC x
  have hw_pos : 0 < dotH1NormSq 2 w := dotH1NormSq_bump_res_pos hR
  obtain ⟨M, _hM0, hM⟩ := exists_smoothTransition_deriv_bound
  have hl2_pos : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos (Real.log_pos (by norm_num))
  let A : ℝ := C * (32 * M ^ 2 / (Real.log 2) ^ 2)
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨K0, hK0⟩ := exists_nat_gt (A / dotH1NormSq 2 w)
  let K : ℕ := max 1 K0
  have hK1 : 1 ≤ K := le_max_left 1 K0
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_gt : A / dotH1NormSq 2 w < (K : ℝ) :=
    lt_of_lt_of_le hK0 (by exact_mod_cast le_max_right 1 K0)
  have hstep := hbd (logCutoffC K) (isSmoothCompact_logCutoffC hK1)
  have hcut : cutoffResolvent 2 bumpC (Complex.I * (R : ℂ)) (logCutoffC K) = w := by
    ext x
    unfold cutoffResolvent
    dsimp [w]
    congr 2
    ext y
    exact bumpC_mul_logCutoffC hK1 y
  rw [hcut] at hstep
  have hdecay := dotH1NormSq_logCutoffC_le hK1 hM
  have hK_frac : ((K : ℝ) + 1) / (K : ℝ) ^ 2 ≤ 2 / (K : ℝ) := by
    have : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      linarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hK_pos) hK_pos]
    nlinarith
  have hdecay2 : dotH1NormSq 2 (logCutoffC K) ≤ (32 * M ^ 2 / (Real.log 2) ^ 2) / (K : ℝ) := by
    calc
      dotH1NormSq 2 (logCutoffC K)
          ≤ 16 * M ^ 2 * ((K : ℝ) + 1) / ((K : ℝ) ^ 2 * (Real.log 2) ^ 2) := hdecay
      _ = (16 * M ^ 2 / (Real.log 2) ^ 2) * (((K : ℝ) + 1) / (K : ℝ) ^ 2) := by
          field_simp [hK_pos.ne', hl2_pos.ne']
      _ ≤ (16 * M ^ 2 / (Real.log 2) ^ 2) * (2 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hK_frac (by positivity)
      _ = (32 * M ^ 2 / (Real.log 2) ^ 2) / (K : ℝ) := by ring
  have hmul : C * dotH1NormSq 2 (logCutoffC K) ≤ A / (K : ℝ) := by
    calc
      C * dotH1NormSq 2 (logCutoffC K)
          ≤ C * ((32 * M ^ 2 / (Real.log 2) ^ 2) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hdecay2 hC
      _ = A / (K : ℝ) := by dsimp [A]; ring
  have hlt : A / (K : ℝ) < dotH1NormSq 2 w := by
    rw [div_lt_iff₀ hK_pos]
    have := (div_lt_iff₀ hw_pos).mp hK_gt
    linarith
  linarith

end OMA.S_mo_266553.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266553.main) := by
  intro hmain
  have h2 := hmain 2 (le_refl 2) OMA.S_mo_266553.Proof.bumpC
    OMA.S_mo_266553.Proof.isSmoothCompact_bumpC
  rcases h2 with ⟨H, hnorm, hinner, hcomp, ι, P, T, hι, hP, _hdiff, _hpole, hagree⟩
  obtain ⟨t, _ht, hz_mem⟩ := OMA.S_mo_266553.Proof.exists_imag_nonpole hP
  let z0 : ℂ := (t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  let R : ℝ := Real.exp t
  have hR : 0 < R := Real.exp_pos t
  have hcov : OMA.S_mo_266553.coverMap 2 z0 = Complex.I * (R : ℂ) :=
    OMA.S_mo_266553.Proof.coverMap_two_imag t
  apply OMA.S_mo_266553.Proof.not_bounded_cutoffResolvent_two_imag hR (sq_nonneg ‖T z0‖)
  intro u hu
  have hact := hagree z0 hz_mem u hu
  rw [hcov] at hact
  have hcu : OMA.S_mo_266553.IsSmoothCompact 2
      (OMA.S_mo_266553.cutoffResolvent 2 OMA.S_mo_266553.Proof.bumpC
        (Complex.I * (R : ℂ)) u) := by
    have hmul_sc : OMA.S_mo_266553.IsSmoothCompact 2
        (fun y => OMA.S_mo_266553.Proof.bumpC y * u y) :=
      ⟨OMA.S_mo_266553.Proof.isSmoothCompact_bumpC.1.mul hu.1,
        OMA.S_mo_266553.Proof.isSmoothCompact_bumpC.2.mul_right⟩
    have hres_cd : ContDiff ℝ (⊤ : ℕ∞)
        (OMA.S_mo_266553.freeResolvent 2 (Complex.I * (R : ℂ))
          (fun y => OMA.S_mo_266553.Proof.bumpC y * u y)) := by
      let fS := hmul_sc.2.toSchwartzMap hmul_sc.1
      let gS := SchwartzMap.smulLeftCLM ℂ
        (fun ξ : OMA.S_mo_266553.Rn 2 =>
          (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + R ^ 2 : ℝ)⁻¹ : ℝ) : ℂ))
        (FourierTransform.fourier fS)
      have heq : OMA.S_mo_266553.freeResolvent 2 (Complex.I * (R : ℂ))
          (fun y => OMA.S_mo_266553.Proof.bumpC y * u y) =
          fun x => (FourierTransform.fourierInv gS) x := by
        ext x
        rw [OMA.S_mo_266553.Proof.freeResolvent_imag_eq_fourierInv, SchwartzMap.fourierInv_coe]
        refine congrFun (congrArg (fun f : OMA.S_mo_266553.Rn 2 → ℂ =>
          FourierTransformInv.fourierInv f) ?_) x
        ext ξ
        dsimp [gS]
        rw [SchwartzMap.smulLeftCLM_apply_apply
          (OMA.S_mo_266553.Proof.hasTemperateGrowth_resolvent_mult_complex hR)]
        simp only [smul_eq_mul, SchwartzMap.fourier_coe, Complex.ofReal_inv]
        rfl
      rw [heq]
      exact (FourierTransform.fourierInv gS).smooth ⊤
    exact ⟨OMA.S_mo_266553.Proof.isSmoothCompact_bumpC.1.mul hres_cd,
      OMA.S_mo_266553.Proof.isSmoothCompact_bumpC.2.mul_right⟩
  rw [← hι.norm_sq_eq _ hcu, ← hι.norm_sq_eq u hu, ← hact]
  have hle : ‖T z0 (ι u)‖ ≤ ‖T z0‖ * ‖ι u‖ := (T z0).le_opNorm (ι u)
  calc
    ‖T z0 (ι u)‖ ^ 2 ≤ (‖T z0‖ * ‖ι u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖T z0‖ ^ 2 * ‖ι u‖ ^ 2 := by ring
