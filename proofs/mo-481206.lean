import OMAStatements.S_mo_481206
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

namespace Mathoverflow481206

section

open Filter MeasureTheory Complex Real
open scoped Topology ENNReal

private noncomputable def fourierLine (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) * f x

private noncomputable def invFourierLine (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ k : ℝ, Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) * g k

private theorem norm_cexp_neg_I_mul_mul (x k : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ))‖ = 1 := by
  have h : -Complex.I * (x : ℂ) * (k : ℂ) = ((-(x * k) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem norm_cexp_I_mul_mul (x k : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * (k : ℂ))‖ = 1 := by
  have h : Complex.I * (x : ℂ) * (k : ℂ) = ((x * k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem fourierLine_continuous {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (fourierLine f) := by
  refine continuous_of_dominated (bound := fun x => ‖f x‖) ?_ ?_ hf.norm ?_
  · intro k
    exact ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · intro k
    filter_upwards with x
    rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul]
  · filter_upwards with x
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_const).mul
        Complex.continuous_ofReal)).mul continuous_const

private theorem norm_fourierLine_le {f : ℝ → ℂ} (k : ℝ) :
    ‖fourierLine f k‖ ≤ ∫ x : ℝ, ‖f x‖ := by
  calc ‖fourierLine f k‖
      ≤ ∫ x : ℝ, ‖Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) * f x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ‖f x‖ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul]

private theorem invFourierLine_eq_fourierLine_neg (g : ℝ → ℂ) (x : ℝ) :
    invFourierLine g x = fourierLine g (-x) := by
  unfold invFourierLine fourierLine
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only; congr 2; push_cast; ring

private theorem invFourierLine_continuous {g : ℝ → ℂ} (hg : Integrable g volume) :
    Continuous (invFourierLine g) := by
  have : invFourierLine g = fun x => fourierLine g (-x) :=
    funext (invFourierLine_eq_fourierLine_neg g)
  rw [this]
  exact (fourierLine_continuous hg).comp continuous_neg

private theorem gaussian_fourier_real {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∫ k : ℝ, ((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) =
      ((Real.sqrt (Real.pi / ε) * Real.exp (-(t ^ 2) / (4 * ε)) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((ε : ℂ)).re := by simpa using hε
  have h1 := fourierIntegral_gaussian (b := (ε : ℂ)) hb (t : ℂ)
  have hlhs : (∫ k : ℝ, ((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (k : ℂ))) =
      ∫ k : ℝ, Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) *
        Complex.exp (-(ε : ℂ) * (k : ℂ) ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only; rw [Complex.ofReal_exp, mul_comm]; congr 2; push_cast; ring
  rw [hlhs, h1]
  have hpi : (0 : ℝ) ≤ Real.pi / ε := div_nonneg Real.pi_pos.le hε.le
  have hhalf : ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hpow : ((Real.pi : ℂ) / (ε : ℂ)) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, hhalf, ← Complex.ofReal_cpow hpi, Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-(t : ℂ) ^ 2 / (4 * (ε : ℂ))) =
      ((Real.exp (-(t ^ 2) / (4 * ε)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [hpow, hexp, Complex.ofReal_mul]

private theorem gaussian_conv_fourier {f : ℝ → ℂ} (hf : Integrable f volume)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ k : ℝ, ((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) * fourierLine f k =
      ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
        ∫ y : ℝ, ((Real.exp (-((x - y) ^ 2) / (4 * ε)) : ℝ) : ℂ) * f y := by
  have hg : Integrable (fun k : ℝ => Real.exp (-ε * k ^ 2)) volume :=
    integrable_exp_neg_mul_sq hε
  have hprod : Integrable (Function.uncurry fun k y : ℝ =>
      (((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (k : ℂ))) * f y)
      (volume.prod volume) := by
    refine (hg.mul_prod hf.norm).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2)))).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd))).mul
            (Complex.continuous_ofReal.comp continuous_fst)))).aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_snd)
    · filter_upwards with p
      simp only [Function.uncurry, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_cexp_I_mul_mul, mul_one, le_refl]
  have h1 : (∫ k : ℝ, ((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) * fourierLine f k) =
      ∫ k : ℝ, ∫ y : ℝ,
        (((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (k : ℂ))) * f y := by
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only; unfold fourierLine; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hexp : Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) *
        Complex.exp (-Complex.I * (y : ℂ) * (k : ℂ)) =
        Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (k : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) *
            (Complex.exp (-Complex.I * (y : ℂ) * (k : ℂ)) * f y)
        = ((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) *
              Complex.exp (-Complex.I * (y : ℂ) * (k : ℂ))) * f y := by ring
      _ = (((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (k : ℂ))) * f y := by rw [hexp]
  rw [h1, integral_integral_swap hprod, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [integral_mul_const, gaussian_fourier_real hε (x - y), Complex.ofReal_mul, mul_assoc]

private theorem gaussian_parseval_identity {f : ℝ → ℂ} (hf : Integrable f volume)
    {ε : ℝ} (hε : 0 < ε) :
    ((∫ k : ℝ, Real.exp (-ε * k ^ 2) * ‖fourierLine f k‖ ^ 2 : ℝ) : ℂ) =
      ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
        ∫ x : ℝ, (∫ y : ℝ,
          ((Real.exp (-((x - y) ^ 2) / (4 * ε)) : ℝ) : ℂ) * f y) * star (f x) := by
  have hg : Integrable (fun k : ℝ => Real.exp (-ε * k ^ 2)) volume :=
    integrable_exp_neg_mul_sq hε
  have hcont : Continuous (fourierLine f) := fourierLine_continuous hf
  rw [show (((∫ k : ℝ, Real.exp (-ε * k ^ 2) * ‖fourierLine f k‖ ^ 2) : ℝ) : ℂ) =
    ∫ k : ℝ, ((Real.exp (-ε * k ^ 2) * ‖fourierLine f k‖ ^ 2 : ℝ) : ℂ) from (integral_ofReal).symm]
  have hstep1 :
      (∫ k : ℝ, ((Real.exp (-ε * k ^ 2) * ‖fourierLine f k‖ ^ 2 : ℝ) : ℂ)) =
      ∫ k : ℝ, ∫ x : ℝ,
        (((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) * fourierLine f k) * star (f x) := by
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    have hnorm : ((‖fourierLine f k‖ ^ 2 : ℝ) : ℂ) =
        fourierLine f k * star (fourierLine f k) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hstar : star (fourierLine f k) =
        ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) * star (f x) := by
      unfold fourierLine; rw [RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal,
        neg_neg, ← RCLike.star_def]
    rw [Complex.ofReal_mul, hnorm, hstar, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; ring
  have hprod1 : Integrable (Function.uncurry fun k x : ℝ =>
      (((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) * fourierLine f k) * star (f x))
      (volume.prod volume) := by
    refine ((hg.mul_const (∫ y : ℝ, ‖f y‖)).mul_prod hf.norm).mono' ?_ ?_
    · exact (((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2)))).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp continuous_fst)))).mul
        (hcont.comp continuous_fst)).aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable (hf.aestronglyMeasurable.comp_snd))
    · filter_upwards with p
      simp only [Function.uncurry, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_cexp_I_mul_mul, mul_one, norm_star]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_fourierLine_le p.1) (Real.exp_pos _).le)
        (norm_nonneg _)
  rw [hstep1, integral_integral_swap hprod1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_mul_const, gaussian_conv_fourier hf hε x, mul_assoc]

private theorem integrable_gauss_kernel_sq {g : ℝ → ℝ} (hg : Integrable g volume)
    (hg0 : ∀ y, 0 ≤ g y) {ε : ℝ} (hε : 0 < ε) :
    Integrable (Function.uncurry fun x y : ℝ =>
        Real.exp (-((x - y) ^ 2) / (4 * ε)) * g y) (volume.prod volume) ∧
      ∫ x : ℝ, ∫ y : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) * g y =
        (2 * Real.sqrt (Real.pi * ε)) * ∫ y : ℝ, g y := by
  have h4ε : (0 : ℝ) < 1 / (4 * ε) := by positivity
  have hg4 : Integrable (fun z : ℝ => Real.exp (-(1 / (4 * ε)) * z ^ 2)) volume :=
    integrable_exp_neg_mul_sq h4ε
  have hint_g : ∫ z : ℝ, Real.exp (-(z ^ 2) / (4 * ε)) = 2 * Real.sqrt (Real.pi * ε) := by
    have heq : (fun z : ℝ => Real.exp (-(z ^ 2) / (4 * ε))) =
        fun z : ℝ => Real.exp (-(1 / (4 * ε)) * z ^ 2) := by ext z; congr 1; ring
    rw [heq, integral_gaussian (1 / (4 * ε))]
    have : Real.pi / (1 / (4 * ε)) = 2 ^ 2 * (Real.pi * ε) := by field_simp; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x y : ℝ =>
      Real.exp (-((x - y) ^ 2) / (4 * ε)) * g y) (volume.prod volume) :=
    (Real.continuous_exp.comp
      (((continuous_fst.sub continuous_snd).pow 2).neg.div_const _)).aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_snd)
  have hprod : Integrable (Function.uncurry fun x y : ℝ =>
      Real.exp (-((x - y) ^ 2) / (4 * ε)) * g y) (volume.prod volume) := by
    refine integrable_prod_iff' hmeas |>.mpr ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · have : (fun x : ℝ => Real.exp (-((x - y) ^ 2) / (4 * ε)) * g y) =
          fun x : ℝ => Real.exp (-(1 / (4 * ε)) * (x - y) ^ 2) * g y := by
        ext x; congr 2; ring
      dsimp only [Function.uncurry]; rw [this]; exact (hg4.comp_sub_right y).mul_const _
    · have : (fun y : ℝ => ∫ x : ℝ, ‖Real.exp (-((x - y) ^ 2) / (4 * ε)) * g y‖) =
          fun y : ℝ => (2 * Real.sqrt (Real.pi * ε)) * g y := by
        ext y
        have hnn : ∀ x : ℝ, 0 ≤ Real.exp (-((x - y) ^ 2) / (4 * ε)) * g y :=
          fun x => mul_nonneg (Real.exp_pos _).le (hg0 y)
        simp_rw [Real.norm_of_nonneg (hnn _)]
        rw [integral_mul_const,
          integral_sub_right_eq_self (fun z : ℝ => Real.exp (-(z ^ 2) / (4 * ε))) y, hint_g]
      dsimp only [Function.uncurry]; rw [this]; exact hg.const_mul _
  refine ⟨hprod, ?_⟩
  rw [integral_integral_swap hprod]
  have : (fun y : ℝ => ∫ x : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) * g y) =
      fun y : ℝ => (2 * Real.sqrt (Real.pi * ε)) * g y := by
    ext y
    rw [integral_mul_const,
      integral_sub_right_eq_self (fun z : ℝ => Real.exp (-(z ^ 2) / (4 * ε))) y, hint_g]
  rw [this, integral_const_mul]

private theorem fourierLine_l2_le {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    MemLp (fourierLine f) 2 volume ∧
      ∫ k : ℝ, ‖fourierLine f k‖ ^ 2 ≤ 2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hfsq : Integrable (fun x : ℝ => ‖f x‖ ^ 2) volume := hf2.integrable_norm_pow (by norm_num)
  have hbound : ∀ {ε : ℝ}, 0 < ε →
      ∫ k : ℝ, Real.exp (-ε * k ^ 2) * ‖fourierLine f k‖ ^ 2 ≤
        2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by
    intro ε hε
    have hid := gaussian_parseval_identity hf1 hε
    obtain ⟨hprod, hswap⟩ := integrable_gauss_kernel_sq hfsq (fun _ => sq_nonneg _) hε
    have h4ε : (0 : ℝ) < 1 / (4 * ε) := by positivity
    have hg4 : Integrable (fun z : ℝ => Real.exp (-(1 / (4 * ε)) * z ^ 2)) volume :=
      integrable_exp_neg_mul_sq h4ε
    have hint_g : ∀ x : ℝ, ∫ y : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) =
        2 * Real.sqrt (Real.pi * ε) := by
      intro x
      have h1 : (fun y : ℝ => Real.exp (-((x - y) ^ 2) / (4 * ε))) =
          fun y : ℝ => Real.exp (-(1 / (4 * ε)) * (y - x) ^ 2) := by ext y; congr 1; ring
      rw [h1, integral_sub_right_eq_self (fun z : ℝ => Real.exp (-(1 / (4 * ε)) * z ^ 2)) x,
        integral_gaussian (1 / (4 * ε))]
      have : Real.pi / (1 / (4 * ε)) = 2 ^ 2 * (Real.pi * ε) := by field_simp; ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h0 : 0 ≤ ∫ k : ℝ, Real.exp (-ε * k ^ 2) * ‖fourierLine f k‖ ^ 2 :=
      integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hpt : ∀ x : ℝ,
        ‖(∫ y : ℝ, ((Real.exp (-((x - y) ^ 2) / (4 * ε)) : ℝ) : ℂ) * f y) * star (f x)‖ ≤
          (1 / 2) * (∫ y : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) * ‖f y‖ ^ 2) +
            Real.sqrt (Real.pi * ε) * ‖f x‖ ^ 2 := by
      intro x
      rw [norm_mul, norm_star]
      have hg_sh : Integrable (fun y : ℝ => Real.exp (-((x - y) ^ 2) / (4 * ε))) volume := by
        have : (fun y : ℝ => Real.exp (-((x - y) ^ 2) / (4 * ε))) =
            fun y : ℝ => Real.exp (-(1 / (4 * ε)) * (y - x) ^ 2) := by ext y; congr 1; ring
        rw [this]; exact hg4.comp_sub_right x
      have h1 : Integrable (fun y : ℝ =>
          Real.exp (-((x - y) ^ 2) / (4 * ε)) * ‖f y‖ ^ 2) volume :=
        hfsq.mono' (hg_sh.aestronglyMeasurable.mul hfsq.aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
            exact mul_le_of_le_one_left (sq_nonneg _)
              (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
      calc ‖∫ y : ℝ, ((Real.exp (-((x - y) ^ 2) / (4 * ε)) : ℝ) : ℂ) * f y‖ * ‖f x‖
          ≤ (∫ y : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) * ‖f y‖) * ‖f x‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ = ∫ y : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) * (‖f y‖ * ‖f x‖) := by
            rw [← integral_mul_const]
            exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
        _ ≤ ∫ y : ℝ, ((1 / 2) * (Real.exp (-((x - y) ^ 2) / (4 * ε)) * ‖f y‖ ^ 2) +
              (1 / 2) * (Real.exp (-((x - y) ^ 2) / (4 * ε)) * ‖f x‖ ^ 2)) := by
            refine integral_mono_of_nonneg
              (Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le (by positivity))
              ((h1.const_mul _).add ((hg_sh.mul_const _).const_mul _))
              (Eventually.of_forall fun y => ?_)
            dsimp only
            have ham : ‖f y‖ * ‖f x‖ ≤ (‖f y‖ ^ 2 + ‖f x‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖f y‖ - ‖f x‖)]
            have hexp0 : 0 ≤ Real.exp (-((x - y) ^ 2) / (4 * ε)) := (Real.exp_pos _).le
            nlinarith [mul_le_mul_of_nonneg_left ham hexp0]
        _ = (1 / 2) * (∫ y : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) * ‖f y‖ ^ 2) +
              Real.sqrt (Real.pi * ε) * ‖f x‖ ^ 2 := by
            rw [integral_add (h1.const_mul _) ((hg_sh.mul_const _).const_mul _),
              integral_const_mul, integral_const_mul, integral_mul_const, hint_g x]
            ring
    have hint_rhs : Integrable (fun x : ℝ =>
        (1 / 2) * (∫ y : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) * ‖f y‖ ^ 2) +
          Real.sqrt (Real.pi * ε) * ‖f x‖ ^ 2) volume :=
      ((show Integrable (fun x : ℝ =>
          ∫ y : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) * ‖f y‖ ^ 2) volume from by
        simpa [Function.uncurry] using hprod.integral_prod_left).const_mul _).add
        (hfsq.const_mul _)
    calc ∫ k : ℝ, Real.exp (-ε * k ^ 2) * ‖fourierLine f k‖ ^ 2
        = ‖((∫ k : ℝ, Real.exp (-ε * k ^ 2) * ‖fourierLine f k‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg h0]
      _ ≤ Real.sqrt (Real.pi / ε) *
          ∫ x : ℝ, ‖(∫ y : ℝ, ((Real.exp (-((x - y) ^ 2) / (4 * ε)) : ℝ) : ℂ) * f y) *
            star (f x)‖ := by
          rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (Real.pi / ε) *
          ∫ x : ℝ, ((1 / 2) * (∫ y : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) * ‖f y‖ ^ 2) +
            Real.sqrt (Real.pi * ε) * ‖f x‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            hint_rhs (Eventually.of_forall hpt)
      _ = 2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by
          have hpl : Integrable (fun x : ℝ =>
              ∫ y : ℝ, Real.exp (-((x - y) ^ 2) / (4 * ε)) * ‖f y‖ ^ 2) volume := by
            simpa [Function.uncurry] using hprod.integral_prod_left
          rw [integral_add (hpl.const_mul _) (hfsq.const_mul _),
            integral_const_mul, integral_const_mul, hswap]
          have hmul : Real.sqrt (Real.pi / ε) * Real.sqrt (Real.pi * ε) = Real.pi := by
            rw [← Real.sqrt_mul (by positivity)]
            have : (Real.pi / ε) * (Real.pi * ε) = Real.pi ^ 2 := by field_simp
            rw [this, Real.sqrt_sq Real.pi_pos.le]
          calc Real.sqrt (Real.pi / ε) *
                (1 / 2 * (2 * Real.sqrt (Real.pi * ε) * ∫ y : ℝ, ‖f y‖ ^ 2) +
                  Real.sqrt (Real.pi * ε) * ∫ x : ℝ, ‖f x‖ ^ 2)
              = 2 * (Real.sqrt (Real.pi / ε) * Real.sqrt (Real.pi * ε)) *
                  ∫ x : ℝ, ‖f x‖ ^ 2 := by ring
            _ = 2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by rw [hmul]
  have hcont : Continuous (fourierLine f) := fourierLine_continuous hf1
  have hlin : ∫⁻ k : ℝ, ENNReal.ofReal (‖fourierLine f k‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2) := by
    have hseq : ∀ k : ℝ, ENNReal.ofReal (‖fourierLine f k‖ ^ 2) =
        ⨆ m : ℕ, ENNReal.ofReal (Real.exp (-(1 / ((m : ℝ) + 1)) * k ^ 2) *
          ‖fourierLine f k‖ ^ 2) := by
      intro k
      refine le_antisymm ?_ (iSup_le fun m => ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (sq_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (by positivity)) (sq_nonneg _)))))
      have h0 : Tendsto (fun m : ℕ => -(1 / ((m : ℝ) + 1)) * k ^ 2) atTop (nhds 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.neg.mul_const (k ^ 2))
      have h1 : Tendsto (fun m : ℕ =>
          Real.exp (-(1 / ((m : ℝ) + 1)) * k ^ 2) * ‖fourierLine f k‖ ^ 2)
          atTop (nhds (‖fourierLine f k‖ ^ 2)) := by
        simpa using (Real.continuous_exp.continuousAt.tendsto.comp h0).mul_const
          (‖fourierLine f k‖ ^ 2)
      have htend := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      exact le_of_tendsto' htend fun m => le_iSup
        (fun n : ℕ => ENNReal.ofReal
          (Real.exp (-(1 / ((n : ℝ) + 1)) * k ^ 2) * ‖fourierLine f k‖ ^ 2)) m
    simp_rw [hseq]
    rw [lintegral_iSup]
    · refine iSup_le fun m => ?_
      have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hint_m : Integrable (fun k : ℝ =>
          Real.exp (-(1 / ((m : ℝ) + 1)) * k ^ 2) * ‖fourierLine f k‖ ^ 2) volume :=
        ((integrable_exp_neg_mul_sq hε).mul_const ((∫ x : ℝ, ‖f x‖) ^ 2)).mono'
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
            (hcont.norm.pow 2)).aestronglyMeasurable
          (Eventually.of_forall fun k => by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierLine_le k) 2) (Real.exp_pos _).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_m
        (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (hbound hε)
    · intro m
      exact (((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
        (hcont.norm.pow 2)).measurable).ennreal_ofReal
    · intro m n hmn k
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 1))) (sq_nonneg _)
  have hint_sq : Integrable (fun k : ℝ => ‖fourierLine f k‖ ^ 2) volume :=
    ⟨(hcont.norm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
        (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint_sq, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hlin

private theorem integral_norm_sq_eq_lp_norm_sq (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, ‖(u : ℝ → ℂ) x‖ ^ 2 = ‖u‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = RCLike.re (@inner ℂ _ _ u u) := (inner_self_eq_norm_sq u).symm
  have hint : Integrable (fun x : ℝ => @inner ℂ _ _ ((u : ℝ → ℂ) x) ((u : ℝ → ℂ) x)) volume :=
    L2.integrable_inner u u
  rw [h1, L2.inner_def]
  change (∫ x : ℝ, ‖(u : ℝ → ℂ) x‖ ^ 2) =
    RCLike.reCLM (∫ x : ℝ, @inner ℂ _ _ ((u : ℝ → ℂ) x) ((u : ℝ → ℂ) x))
  rw [← RCLike.reCLM.integral_comp_comm hint]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (inner_self_eq_norm_sq (𝕜 := ℂ) ((u : ℝ → ℂ) x)).symm)

private theorem memLp_two_toReal_sq {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h1 : ‖hf.toLp f‖ = (eLpNorm f 2 volume).toReal := Lp.norm_toLp f hf
  rw [← h1, ← integral_norm_sq_eq_lp_norm_sq (hf.toLp f)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

private theorem trunc_l1_and_l2 (u : Lp ℂ 2 (volume : Measure ℝ)) (m : ℕ) :
    Integrable (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ)) volume ∧
      MemLp (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ)) 2 volume := by
  have hm2 : MemLp (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ)) 2 volume :=
    (Lp.memLp u).indicator measurableSet_Icc
  refine ⟨?_, hm2⟩
  rw [integrable_indicator_iff measurableSet_Icc]
  exact ((Lp.memLp u).restrict (Set.Icc (-(m : ℝ)) (m : ℝ))).integrable one_le_two

private theorem trunc_tendsto_lp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun m : ℕ => (trunc_l1_and_l2 u m).2.toLp _) atTop (nhds u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun m : ℕ =>
      ∫ x : ℝ, ‖(u : ℝ → ℂ) x -
        Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ) x‖ ^ 2)
      atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(u : ℝ → ℂ) x‖ ^ 2) ?_
      ((Lp.memLp u).integrable_norm_pow (by norm_num)) ?_ ?_
    · intro m
      exact (((Lp.memLp u).sub (trunc_l1_and_l2 u m).2).aestronglyMeasurable.norm.pow 2)
    · intro m
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ Set.Icc (-(m : ℝ)) (m : ℝ)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    · filter_upwards with x
      obtain ⟨N, hN⟩ := exists_nat_ge |x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have hx : x ∈ Set.Icc (-(m : ℝ)) (m : ℝ) :=
        abs_le.mp (hN.trans (Nat.cast_le.mpr hm))
      simp [Set.indicator_of_mem hx]
  have heq : (fun m : ℕ => ‖(trunc_l1_and_l2 u m).2.toLp _ - u‖) =
      fun m : ℕ => Real.sqrt (∫ x : ℝ, ‖(u : ℝ → ℂ) x -
        Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ) x‖ ^ 2) := by
    ext m
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _), ← integral_norm_sq_eq_lp_norm_sq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u ((trunc_l1_and_l2 u m).2.toLp _),
      (trunc_l1_and_l2 u m).2.coeFn_toLp] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  rw [heq, show (0 : ℝ) = Real.sqrt 0 by simp]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hsq

private theorem fourierLine_sub {f g : ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    fourierLine (f - g) = fourierLine f - fourierLine g := by
  ext k; unfold fourierLine
  simp only [Pi.sub_apply, mul_sub]
  exact integral_sub
    (hf.norm.mono' (((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).aestronglyMeasurable).mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul]))
    (hg.norm.mono' (((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).aestronglyMeasurable).mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul]))

private theorem fourierLine_trunc_cauchy (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ v : Lp ℂ 2 (volume : Measure ℝ),
      Tendsto (fun m : ℕ =>
        (fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.toLp _)
        atTop (nhds v) := by
  set seq : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun m =>
    (fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.toLp _
  set useq : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun m => (trunc_l1_and_l2 u m).2.toLp _
  have hcau : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc : CauchySeq useq := (trunc_tendsto_lp u).cauchySeq
    rw [Metric.cauchySeq_iff] at hc
    obtain ⟨N, hN⟩ := hc (ε / Real.sqrt (2 * Real.pi)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hdiff := fourierLine_l2_le
      ((trunc_l1_and_l2 u m).1.sub (trunc_l1_and_l2 u n).1)
      ((trunc_l1_and_l2 u m).2.sub (trunc_l1_and_l2 u n).2)
    have h1 : ‖seq m - seq n‖ ^ 2 ≤ 2 * Real.pi * ‖useq m - useq n‖ ^ 2 := by
      rw [← integral_norm_sq_eq_lp_norm_sq, ← integral_norm_sq_eq_lp_norm_sq]
      have hl : (∫ k : ℝ, ‖((seq m - seq n : Lp ℂ 2 volume) : ℝ → ℂ) k‖ ^ 2) =
          ∫ k : ℝ, ‖fourierLine (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ) -
            Set.indicator (Set.Icc (-(n : ℝ)) (n : ℝ)) (u : ℝ → ℂ)) k‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (seq m) (seq n),
          (fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.coeFn_toLp,
          (fourierLine_l2_le (trunc_l1_and_l2 u n).1 (trunc_l1_and_l2 u n).2).1.coeFn_toLp]
          with k hk hkm hkn
        rw [hk, fourierLine_sub (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u n).1]
        rw [Pi.sub_apply, Pi.sub_apply, hkm, hkn]
      have hr : (∫ x : ℝ, ‖((useq m - useq n : Lp ℂ 2 volume) : ℝ → ℂ) x‖ ^ 2) =
          ∫ x : ℝ, ‖(Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ) -
            Set.indicator (Set.Icc (-(n : ℝ)) (n : ℝ)) (u : ℝ → ℂ)) x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (useq m) (useq n),
          (trunc_l1_and_l2 u m).2.coeFn_toLp, (trunc_l1_and_l2 u n).2.coeFn_toLp]
          with x hx hxm hxn
        rw [hx, Pi.sub_apply, Pi.sub_apply, hxm, hxn]
      rw [hl, hr]; exact hdiff.2
    have h2 : ‖seq m - seq n‖ ≤ Real.sqrt (2 * Real.pi) * ‖useq m - useq n‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (seq m - seq n))]
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    have h3 : ‖useq m - useq n‖ < ε / Real.sqrt (2 * Real.pi) := by
      simpa [dist_eq_norm] using hN m hm n hn
    calc ‖seq m - seq n‖
        ≤ Real.sqrt (2 * Real.pi) * ‖useq m - useq n‖ := h2
      _ < Real.sqrt (2 * Real.pi) * (ε / Real.sqrt (2 * Real.pi)) :=
          mul_lt_mul_of_pos_left h3 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact cauchySeq_tendsto_of_complete hcau

private noncomputable def plancherelFn (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  Classical.choose (fourierLine_trunc_cauchy u)

private theorem plancherelFn_tendsto (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun m : ℕ =>
      (fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.toLp _)
      atTop (nhds (plancherelFn u)) :=
  Classical.choose_spec (fourierLine_trunc_cauchy u)

private theorem plancherelFn_eq_of_l1 {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    plancherelFn (hf2.toLp f) = (fourierLine_l2_le hf1 hf2).1.toLp (fourierLine f) := by
  set u := hf2.toLp f
  refine tendsto_nhds_unique (plancherelFn_tendsto u) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ m : ℕ,
      ‖(fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.toLp _ -
        (fourierLine_l2_le hf1 hf2).1.toLp (fourierLine f)‖ ≤
      Real.sqrt (2 * Real.pi) * ‖(trunc_l1_and_l2 u m).2.toLp _ - u‖ := by
    intro m
    have hu_l1 : Integrable (u : ℝ → ℂ) volume := hf1.congr hf2.coeFn_toLp.symm
    have hfu : fourierLine (u : ℝ → ℂ) = fourierLine f := by
      ext k; unfold fourierLine
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx]
    have hdiff := fourierLine_l2_le ((trunc_l1_and_l2 u m).1.sub hu_l1)
      ((trunc_l1_and_l2 u m).2.sub (Lp.memLp u))
    rw [← Real.sqrt_sq (norm_nonneg _)]
    have hsr : Real.sqrt (2 * Real.pi * ‖(trunc_l1_and_l2 u m).2.toLp _ - u‖ ^ 2) =
        Real.sqrt (2 * Real.pi) * ‖(trunc_l1_and_l2 u m).2.toLp _ - u‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    rw [← hsr]; refine Real.sqrt_le_sqrt ?_
    rw [← integral_norm_sq_eq_lp_norm_sq, ← integral_norm_sq_eq_lp_norm_sq]
    have hl : (∫ k : ℝ, ‖(((fourierLine_l2_le (trunc_l1_and_l2 u m).1
          (trunc_l1_and_l2 u m).2).1.toLp _ -
          (fourierLine_l2_le hf1 hf2).1.toLp (fourierLine f) : Lp ℂ 2 volume) : ℝ → ℂ) k‖ ^ 2) =
        ∫ k : ℝ, ‖fourierLine (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ) -
          (u : ℝ → ℂ)) k‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          ((fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.toLp _)
          ((fourierLine_l2_le hf1 hf2).1.toLp (fourierLine f)),
        (fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.coeFn_toLp,
        (fourierLine_l2_le hf1 hf2).1.coeFn_toLp] with k hk h1 h2
      rw [hk, fourierLine_sub (trunc_l1_and_l2 u m).1 hu_l1, hfu]
      rw [Pi.sub_apply, Pi.sub_apply, h1, h2]
    have hr : (∫ x : ℝ, ‖(((trunc_l1_and_l2 u m).2.toLp _ - u : Lp ℂ 2 volume) : ℝ → ℂ) x‖ ^ 2) =
        ∫ x : ℝ, ‖(Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ) -
          (u : ℝ → ℂ)) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((trunc_l1_and_l2 u m).2.toLp _) u,
        (trunc_l1_and_l2 u m).2.coeFn_toLp] with x hx h1
      rw [hx, Pi.sub_apply, Pi.sub_apply, h1]
    rw [hl, hr]; exact hdiff.2
  refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (trunc_tendsto_lp u)).const_mul
    (Real.sqrt (2 * Real.pi)))

private noncomputable def plancherelOp :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := plancherelFn
      map_add' := fun u v => by
        have hadd : ∀ m : ℕ,
            (fourierLine_l2_le (trunc_l1_and_l2 (u + v) m).1
              (trunc_l1_and_l2 (u + v) m).2).1.toLp _ =
            (fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.toLp _ +
            (fourierLine_l2_le (trunc_l1_and_l2 v m).1 (trunc_l1_and_l2 v m).2).1.toLp _ := by
          intro m
          rw [Lp.ext_iff]
          have hpt : fourierLine (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ))
              (((u + v : Lp ℂ 2 volume) : ℝ → ℂ))) =
              fourierLine (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ)) +
              fourierLine (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (v : ℝ → ℂ)) := by
            ext k; unfold fourierLine; simp only [Pi.add_apply]
            have hae : (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) *
                Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ))
                  (((u + v : Lp ℂ 2 volume) : ℝ → ℂ)) x) =ᵐ[volume]
                fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) *
                  Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ) x +
                  Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) *
                  Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (v : ℝ → ℂ) x := by
              filter_upwards [Lp.coeFn_add u v] with x hx
              by_cases hm : x ∈ Set.Icc (-(m : ℝ)) (m : ℝ)
              · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm,
                  Set.indicator_of_mem hm, hx, Pi.add_apply, mul_add]
              · simp [Set.indicator_of_notMem hm]
            rw [integral_congr_ae hae, integral_add]
            · exact (trunc_l1_and_l2 u m).1.norm.mono'
                (((Complex.continuous_exp.comp
                  ((continuous_const.mul Complex.continuous_ofReal).mul
                    continuous_const)).aestronglyMeasurable).mul
                  (trunc_l1_and_l2 u m).1.aestronglyMeasurable)
                (Eventually.of_forall fun x => by
                  rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul])
            · exact (trunc_l1_and_l2 v m).1.norm.mono'
                (((Complex.continuous_exp.comp
                  ((continuous_const.mul Complex.continuous_ofReal).mul
                    continuous_const)).aestronglyMeasurable).mul
                  (trunc_l1_and_l2 v m).1.aestronglyMeasurable)
                (Eventually.of_forall fun x => by
                  rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul])
          filter_upwards [(fourierLine_l2_le (trunc_l1_and_l2 (u + v) m).1
              (trunc_l1_and_l2 (u + v) m).2).1.coeFn_toLp,
            Lp.coeFn_add
              ((fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.toLp _)
              ((fourierLine_l2_le (trunc_l1_and_l2 v m).1 (trunc_l1_and_l2 v m).2).1.toLp _),
            (fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.coeFn_toLp,
            (fourierLine_l2_le (trunc_l1_and_l2 v m).1 (trunc_l1_and_l2 v m).2).1.coeFn_toLp]
            with k h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4, hpt, Pi.add_apply]
        refine tendsto_nhds_unique (plancherelFn_tendsto (u + v)) ?_
        simp_rw [hadd]
        exact (plancherelFn_tendsto u).add (plancherelFn_tendsto v)
      map_smul' := fun c u => by
        have hsm : ∀ m : ℕ,
            (fourierLine_l2_le (trunc_l1_and_l2 (c • u) m).1
              (trunc_l1_and_l2 (c • u) m).2).1.toLp _ =
            c • (fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.toLp _ := by
          intro m
          rw [Lp.ext_iff]
          have hpt : fourierLine (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ))
              (((c • u : Lp ℂ 2 volume) : ℝ → ℂ))) =
              c • fourierLine (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ)) := by
            ext k; unfold fourierLine; simp only [Pi.smul_apply, smul_eq_mul]
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c u] with x hx
            by_cases hm : x ∈ Set.Icc (-(m : ℝ)) (m : ℝ)
            · simp only [Set.indicator_of_mem hm, hx, Pi.smul_apply, smul_eq_mul]; ring
            · simp [Set.indicator_of_notMem hm]
          filter_upwards [(fourierLine_l2_le (trunc_l1_and_l2 (c • u) m).1
              (trunc_l1_and_l2 (c • u) m).2).1.coeFn_toLp,
            Lp.coeFn_smul c
              ((fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.toLp _),
            (fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).1.coeFn_toLp]
            with k h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3, hpt, Pi.smul_apply]
        refine tendsto_nhds_unique (plancherelFn_tendsto (c • u)) ?_
        simp_rw [hsm]
        exact (plancherelFn_tendsto u).const_smul c }
    (Real.sqrt (2 * Real.pi))
    (fun u => by
      have hrhs : Tendsto (fun m : ℕ =>
          Real.sqrt (2 * Real.pi) * ‖(trunc_l1_and_l2 u m).2.toLp _‖)
          atTop (nhds (Real.sqrt (2 * Real.pi) * ‖u‖)) :=
        ((continuous_norm.tendsto _).comp (trunc_tendsto_lp u)).const_mul _
      refine le_of_tendsto_of_tendsto'
        ((continuous_norm.tendsto _).comp (plancherelFn_tendsto u)) hrhs fun m => ?_
      have hsr : Real.sqrt (2 * Real.pi * ‖(trunc_l1_and_l2 u m).2.toLp _‖ ^ 2) =
          Real.sqrt (2 * Real.pi) * ‖(trunc_l1_and_l2 u m).2.toLp _‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
      dsimp only [Function.comp_def]
      rw [← Real.sqrt_sq (norm_nonneg _), ← hsr]; refine Real.sqrt_le_sqrt ?_
      rw [← integral_norm_sq_eq_lp_norm_sq, ← integral_norm_sq_eq_lp_norm_sq]
      have hl : (∫ k : ℝ, ‖(((fourierLine_l2_le (trunc_l1_and_l2 u m).1
            (trunc_l1_and_l2 u m).2).1.toLp _ : Lp ℂ 2 volume) : ℝ → ℂ) k‖ ^ 2) =
          ∫ k : ℝ, ‖fourierLine (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ))
            (u : ℝ → ℂ)) k‖ ^ 2 :=
        integral_congr_ae ((fourierLine_l2_le (trunc_l1_and_l2 u m).1
          (trunc_l1_and_l2 u m).2).1.coeFn_toLp.mono fun _ h => by simp [h])
      have hr : (∫ x : ℝ, ‖(((trunc_l1_and_l2 u m).2.toLp _ : Lp ℂ 2 volume) : ℝ → ℂ) x‖ ^ 2) =
          ∫ x : ℝ, ‖Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (u : ℝ → ℂ) x‖ ^ 2 :=
        integral_congr_ae ((trunc_l1_and_l2 u m).2.coeFn_toLp.mono fun _ h => by simp [h])
      rw [hl, hr]
      exact (fourierLine_l2_le (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2).2)

private theorem reflect_mp :
    MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) (volume : Measure ℝ) :=
  Measure.measurePreserving_neg volume

private noncomputable def reflectLp :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ((Lp.memLp u).comp_measurePreserving reflect_mp).toLp
        ((u : ℝ → ℂ) ∘ Neg.neg)
      map_add' := fun u v => by
        rw [Lp.ext_iff]
        filter_upwards [((Lp.memLp (u + v)).comp_measurePreserving reflect_mp).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp u).comp_measurePreserving reflect_mp).toLp _)
            (((Lp.memLp v).comp_measurePreserving reflect_mp).toLp _),
          ((Lp.memLp u).comp_measurePreserving reflect_mp).coeFn_toLp,
          ((Lp.memLp v).comp_measurePreserving reflect_mp).coeFn_toLp,
          reflect_mp.quasiMeasurePreserving.ae (Lp.coeFn_add u v)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]; exact h5
      map_smul' := fun c u => by
        rw [Lp.ext_iff]
        filter_upwards [((Lp.memLp (c • u)).comp_measurePreserving reflect_mp).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp u).comp_measurePreserving reflect_mp).toLp _),
          ((Lp.memLp u).comp_measurePreserving reflect_mp).coeFn_toLp,
          reflect_mp.quasiMeasurePreserving.ae (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
        dsimp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, h3]; exact h4 }
    1
    (fun u => by
      rw [one_mul]; change ‖((Lp.memLp u).comp_measurePreserving reflect_mp).toLp _‖ ≤ ‖u‖
      rw [Lp.norm_toLp]
      have : eLpNorm ((u : ℝ → ℂ) ∘ Neg.neg) 2 volume =
          eLpNorm (u : ℝ → ℂ) 2 volume :=
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) reflect_mp
      rw [this, ← Lp.norm_def])

private theorem reflectLp_coeFn (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (reflectLp u : ℝ → ℂ) =ᵐ[volume] fun x => (u : ℝ → ℂ) (-x) :=
  ((Lp.memLp u).comp_measurePreserving reflect_mp).coeFn_toLp

private noncomputable def invPlancherelOp :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  reflectLp.comp plancherelOp

private theorem plancherelOp_coeFn_of_l1 {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    (plancherelOp (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] fourierLine f := by
  change (plancherelFn (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] fourierLine f
  rw [plancherelFn_eq_of_l1 hf1 hf2]
  exact (fourierLine_l2_le hf1 hf2).1.coeFn_toLp

private theorem invPlancherelOp_coeFn_of_l1 {g : ℝ → ℂ} (hg1 : Integrable g volume)
    (hg2 : MemLp g 2 volume) :
    (invPlancherelOp (hg2.toLp g) : ℝ → ℂ) =ᵐ[volume] invFourierLine g := by
  have h1 := plancherelOp_coeFn_of_l1 hg1 hg2
  have h2 : (reflectLp (plancherelOp (hg2.toLp g)) : ℝ → ℂ) =ᵐ[volume]
      fun x => (plancherelOp (hg2.toLp g) : ℝ → ℂ) (-x) :=
    ((Lp.memLp (plancherelOp (hg2.toLp g))).comp_measurePreserving reflect_mp).coeFn_toLp
  filter_upwards [h2, reflect_mp.quasiMeasurePreserving.ae h1] with x hx1 hx2
  change (reflectLp (plancherelOp (hg2.toLp g)) : ℝ → ℂ) x = _
  rw [hx1, hx2, invFourierLine_eq_fourierLine_neg]

private theorem reflectLp_plancherelOp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    plancherelOp (reflectLp u) = invPlancherelOp u := by
  have htrunc : ∀ {f : ℝ → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume),
      plancherelOp (reflectLp (hf2.toLp f)) = invPlancherelOp (hf2.toLp f) := by
    intro f hf1 hf2
    have hfn1 : Integrable (fun x : ℝ => f (-x)) volume := hf1.comp_neg
    have hfn2 : MemLp (fun x : ℝ => f (-x)) 2 volume := hf2.comp_measurePreserving reflect_mp
    have href : reflectLp (hf2.toLp f) = hfn2.toLp (fun x => f (-x)) := by
      rw [Lp.ext_iff]
      filter_upwards [reflectLp_coeFn (hf2.toLp f), hfn2.coeFn_toLp,
        reflect_mp.quasiMeasurePreserving.ae hf2.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2]; exact h3
    rw [href, Lp.ext_iff]
    filter_upwards [plancherelOp_coeFn_of_l1 hfn1 hfn2,
      invPlancherelOp_coeFn_of_l1 hf1 hf2] with k h1 h2
    rw [h1, h2]; unfold fourierLine invFourierLine
    have hsub := integral_neg_eq_self
      (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) * f (-x))
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; simp only [neg_neg]; congr 2; push_cast; ring
  refine tendsto_nhds_unique
    ((plancherelOp.comp reflectLp).continuous.continuousAt.tendsto.comp (trunc_tendsto_lp u)) ?_
  have hseq : ∀ m : ℕ, (plancherelOp.comp reflectLp) ((trunc_l1_and_l2 u m).2.toLp _) =
      invPlancherelOp ((trunc_l1_and_l2 u m).2.toLp _) :=
    fun m => htrunc (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2
  simp_rw [Function.comp_def, hseq]
  exact invPlancherelOp.continuous.continuousAt.tendsto.comp (trunc_tendsto_lp u)

private theorem plancherelOp_adjoint (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    @inner ℂ _ _ (plancherelOp u) v = @inner ℂ _ _ u (invPlancherelOp v) := by
  have hl1 : ∀ {f g : ℝ → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
      (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume),
      @inner ℂ _ _ (plancherelOp (hf2.toLp f)) (hg2.toLp g) =
        @inner ℂ _ _ (hf2.toLp f) (invPlancherelOp (hg2.toLp g)) := by
    intro f g hf1 hf2 hg1 hg2
    rw [L2.inner_def, L2.inner_def]
    have hl : (∫ k : ℝ, @inner ℂ _ _ ((plancherelOp (hf2.toLp f) : ℝ → ℂ) k)
          (((hg2.toLp g) : ℝ → ℂ) k)) =
        ∫ k : ℝ, star (fourierLine f k) * g k := by
      refine integral_congr_ae ?_
      filter_upwards [plancherelOp_coeFn_of_l1 hf1 hf2, hg2.coeFn_toLp] with k h1 h2
      simp [h1, h2, RCLike.star_def, mul_comm]
    have hr : (∫ x : ℝ, @inner ℂ _ _ (((hf2.toLp f) : ℝ → ℂ) x)
          ((invPlancherelOp (hg2.toLp g) : ℝ → ℂ) x)) =
        ∫ x : ℝ, star (f x) * invFourierLine g x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp, invPlancherelOp_coeFn_of_l1 hg1 hg2] with x h1 h2
      simp [h1, h2, RCLike.star_def, mul_comm]
    rw [hl, hr]
    have hprod : Integrable (Function.uncurry fun k x : ℝ =>
        Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) * star (f x) * g k)
        (volume.prod volume) := by
      refine (hg1.norm.mul_prod hf1.norm).mono' ?_ ?_
      · exact ((Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp continuous_fst))).aestronglyMeasurable.mul
          (continuous_star.comp_aestronglyMeasurable
            (hf1.aestronglyMeasurable.comp_snd))).mul
          (hg1.aestronglyMeasurable.comp_fst)
      · filter_upwards with p
        simp only [Function.uncurry, norm_mul, norm_cexp_I_mul_mul, one_mul, norm_star]
        rw [mul_comm]
    have hstep : (∫ k : ℝ, star (fourierLine f k) * g k) =
        ∫ k : ℝ, ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) * star (f x) * g k := by
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only; unfold fourierLine; rw [RCLike.star_def, ← integral_conj, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal,
        neg_neg]
    rw [hstep, integral_integral_swap hprod]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; unfold invFourierLine; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun k => by dsimp only; ring)
  refine tendsto_nhds_unique
    (Filter.Tendsto.inner
      (plancherelOp.continuous.continuousAt.tendsto.comp (trunc_tendsto_lp u))
      (trunc_tendsto_lp v)) ?_
  have hseq : ∀ m : ℕ,
      @inner ℂ _ _ (plancherelOp ((trunc_l1_and_l2 u m).2.toLp _))
        ((trunc_l1_and_l2 v m).2.toLp _) =
      @inner ℂ _ _ ((trunc_l1_and_l2 u m).2.toLp _)
        (invPlancherelOp ((trunc_l1_and_l2 v m).2.toLp _)) :=
    fun m => hl1 (trunc_l1_and_l2 u m).1 (trunc_l1_and_l2 u m).2
      (trunc_l1_and_l2 v m).1 (trunc_l1_and_l2 v m).2
  simp_rw [Function.comp_def, hseq]
  exact Filter.Tendsto.inner (trunc_tendsto_lp u)
    (invPlancherelOp.continuous.continuousAt.tendsto.comp (trunc_tendsto_lp v))

private theorem invPlancherelOp_comp_cc {f : ℝ → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    invPlancherelOp (plancherelOp ((hfc.memLp_of_hasCompactSupport hfs).toLp f)) =
      ((2 * Real.pi : ℝ) : ℂ) • (hfc.memLp_of_hasCompactSupport hfs).toLp f := by
  have hf1 : Integrable f volume := hfc.integrable_of_hasCompactSupport hfs
  have hf2 : MemLp f 2 volume := hfc.memLp_of_hasCompactSupport hfs
  obtain ⟨M, hM⟩ := hfs.exists_bound_of_continuous hfc
  have hfl2 : MemLp (fourierLine f) 2 volume := (fourierLine_l2_le hf1 hf2).1
  set gm : ℕ → ℝ → ℂ := fun m k =>
    ((Real.exp (-(1 / ((m : ℝ) + 1)) * k ^ 2) : ℝ) : ℂ) * fourierLine f k
  have hgm1 : ∀ m, Integrable (gm m) volume := fun m =>
    ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)).mul_const
      (∫ x, ‖f x‖)).mono'
      (((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).mul
        (fourierLine_continuous hf1)).aestronglyMeasurable)
      (Eventually.of_forall fun k => by
        dsimp only [gm]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (norm_fourierLine_le k) (Real.exp_pos _).le)
  have hgm2 : ∀ m, MemLp (gm m) 2 volume := fun m =>
    MemLp.mono' hfl2.norm (((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).mul
      (fourierLine_continuous hf1)).aestronglyMeasurable)
      (Eventually.of_forall fun k => by
        dsimp only [gm]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (by positivity)) (sq_nonneg _))))
  have hgm_tend : Tendsto (fun m => (hgm2 m).toLp (gm m)) atTop
      (nhds (plancherelOp (hf2.toLp f))) := by
    rw [show plancherelOp (hf2.toLp f) = hfl2.toLp (fourierLine f) from
      plancherelFn_eq_of_l1 hf1 hf2, tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun m : ℕ => ∫ k : ℝ, ‖gm m k - fourierLine f k‖ ^ 2)
        atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence
        (fun k => (2 * ‖fourierLine f k‖) ^ 2)
        (fun m => (((hgm2 m).sub hfl2).aestronglyMeasurable.norm.pow 2))
        ((hfl2.integrable_norm_pow (by norm_num)).const_mul 4 |>.congr
          (Eventually.of_forall fun k => by dsimp only; ring))
        (fun m => Eventually.of_forall fun k => by
          dsimp only [gm]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖((Real.exp (-(1 / ((m : ℝ) + 1)) * k ^ 2) : ℝ) : ℂ) * fourierLine f k -
                  fourierLine f k‖
              ≤ ‖fourierLine f k‖ + ‖fourierLine f k‖ := by
                refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
                exact mul_le_of_le_one_left (norm_nonneg _)
                  (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                    (neg_nonpos.mpr (by positivity)) (sq_nonneg _)))
            _ = 2 * ‖fourierLine f k‖ := (two_mul _).symm)
        (Eventually.of_forall fun k => by
          dsimp only [gm]
          have h0 : Tendsto (fun m : ℕ => -(1 / ((m : ℝ) + 1)) * k ^ 2) atTop (nhds 0) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.neg.mul_const (k ^ 2))
          have h1 : Tendsto (fun m : ℕ =>
              ((Real.exp (-(1 / ((m : ℝ) + 1)) * k ^ 2) : ℝ) : ℂ) * fourierLine f k -
                fourierLine f k) atTop (nhds 0) := by
            simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp
              (Real.continuous_exp.continuousAt.tendsto.comp h0)).mul_const
              (fourierLine f k)).sub_const (fourierLine f k)
          simpa using (continuous_norm.continuousAt.tendsto.comp h1).pow 2)
    have heq : (fun m : ℕ => ‖(hgm2 m).toLp (gm m) - hfl2.toLp (fourierLine f)‖) =
        fun m : ℕ => Real.sqrt (∫ k : ℝ, ‖gm m k - fourierLine f k‖ ^ 2) := by
      ext m
      rw [← Real.sqrt_sq (norm_nonneg _), ← integral_norm_sq_eq_lp_norm_sq]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hgm2 m).toLp (gm m)) (hfl2.toLp (fourierLine f)),
        (hgm2 m).coeFn_toLp, hfl2.coeFn_toLp] with k h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [heq, show (0 : ℝ) = Real.sqrt 0 by simp]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hinv_pt : ∀ m x, invFourierLine (gm m) x = ((2 * Real.pi : ℝ) : ℂ) *
      ∫ u : ℝ, ((Real.exp (-(u ^ 2)) / Real.sqrt Real.pi : ℝ) : ℂ) *
        f (x - 2 * Real.sqrt (1 / ((m : ℝ) + 1)) * u) := by
    intro m x
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have h1 : invFourierLine (gm m) x =
        ∫ k : ℝ, ((Real.exp (-ε * k ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) * fourierLine f k := by
      unfold invFourierLine
      exact integral_congr_ae (Eventually.of_forall fun k => by dsimp only [gm]; ring)
    rw [h1, gaussian_conv_fourier hf1 hε x]
    set s : ℝ := 2 * Real.sqrt ε
    have hs : 0 < s := by positivity
    have hsub1 := integral_sub_left_eq_self
      (fun z : ℝ => ((Real.exp (-(z ^ 2) / (4 * ε)) : ℝ) : ℂ) * f (x - z)) volume x
    simp_rw [sub_sub_cancel] at hsub1
    rw [hsub1]
    have hsub2 := Measure.integral_comp_mul_left
      (fun z : ℝ => ((Real.exp (-(z ^ 2) / (4 * ε)) : ℝ) : ℂ) * f (x - z)) s
    rw [abs_inv, abs_of_pos hs, Complex.real_smul, Complex.ofReal_inv] at hsub2
    have hsub3 : (∫ y : ℝ, ((Real.exp (-(y ^ 2) / (4 * ε)) : ℝ) : ℂ) * f (x - y)) =
        (s : ℂ) * ∫ u : ℝ, ((Real.exp (-((s * u) ^ 2) / (4 * ε)) : ℝ) : ℂ) * f (x - s * u) := by
      rw [hsub2, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'), one_mul]
    rw [hsub3, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    have hexp2 : -((s * u) ^ 2) / (4 * ε) = -(u ^ 2) := by
      have : s ^ 2 = 4 * ε := by dsimp only [s]; rw [mul_pow, Real.sq_sqrt hε.le]; ring
      calc -((s * u) ^ 2) / (4 * ε) = -(s ^ 2 * u ^ 2) / (4 * ε) := by ring
        _ = -(4 * ε * u ^ 2) / (4 * ε) := by rw [this]
        _ = -(u ^ 2) := by field_simp
    have hcoef : Real.sqrt (Real.pi / ε) * s = 2 * Real.pi / Real.sqrt Real.pi := by
      rw [Real.sqrt_div Real.pi_pos.le]
      have hsp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      simp only [s]
      field_simp [(Real.sqrt_pos.mpr hε).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      linarith
    rw [hexp2]
    calc ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) * (s : ℂ) *
            (((Real.exp (-(u ^ 2)) : ℝ) : ℂ) * f (x - s * u))
        = ((Real.sqrt (Real.pi / ε) * s * Real.exp (-(u ^ 2)) : ℝ) : ℂ) * f (x - s * u) := by
            push_cast; ring
      _ = ((2 * Real.pi : ℝ) : ℂ) *
            (((Real.exp (-(u ^ 2)) / Real.sqrt Real.pi : ℝ) : ℂ) * f (x - s * u)) := by
            rw [hcoef]; push_cast; ring
  have hpair : ∀ {g : ℝ → ℂ} (hgc : Continuous g) (hgs : HasCompactSupport g),
      @inner ℂ _ _ (invPlancherelOp (plancherelOp (hf2.toLp f)))
        ((hgc.memLp_of_hasCompactSupport hgs).toLp g) =
      @inner ℂ _ _ (((2 * Real.pi : ℝ) : ℂ) • hf2.toLp f)
        ((hgc.memLp_of_hasCompactSupport hgs).toLp g) := by
    intro g hgc hgs
    set w : Lp ℂ 2 (volume : Measure ℝ) :=
    (hgc.memLp_of_hasCompactSupport (μ := volume) hgs).toLp g
    have hg1 : Integrable g volume := hgc.integrable_of_hasCompactSupport hgs
    refine tendsto_nhds_unique
      ((invPlancherelOp.continuous.continuousAt.tendsto.comp hgm_tend).inner tendsto_const_nhds) ?_
    have heval : ∀ m, @inner ℂ _ _ (invPlancherelOp ((hgm2 m).toLp (gm m))) w =
        ∫ x : ℝ, star (invFourierLine (gm m) x) * g x := fun m => by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [invPlancherelOp_coeFn_of_l1 (hgm1 m) (hgm2 m),
        (hgc.memLp_of_hasCompactSupport (μ := volume) hgs).coeFn_toLp] with x h1 h2
      change @inner ℂ _ _ _ ((w : ℝ → ℂ) x) = _
      rw [h1, h2]; simp [RCLike.star_def, mul_comm]
    have hrhs_eq : @inner ℂ _ _ (((2 * Real.pi : ℝ) : ℂ) • hf2.toLp f) w =
        ∫ x : ℝ, star (((2 * Real.pi : ℝ) : ℂ) * f x) * g x := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ((2 * Real.pi : ℝ) : ℂ) (hf2.toLp f), hf2.coeFn_toLp,
        (hgc.memLp_of_hasCompactSupport (μ := volume) hgs).coeFn_toLp] with x h0 h1 h2
      change @inner ℂ _ _ _ ((w : ℝ → ℂ) x) = _
      rw [h0, Pi.smul_apply, h1, h2, smul_eq_mul]
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, RCLike.star_def]; ring
    have heq_ev : (fun m => @inner ℂ _ _ (invPlancherelOp ((hgm2 m).toLp (gm m))) w) =
        fun m => ∫ x : ℝ, star (invFourierLine (gm m) x) * g x := funext heval
    dsimp only [Function.comp_def]; rw [heq_ev, hrhs_eq]
    have hw_int : Integrable (fun u : ℝ => Real.exp (-(u ^ 2)) / Real.sqrt Real.pi) volume := by
      have : (fun u : ℝ => Real.exp (-(u ^ 2)) / Real.sqrt Real.pi) =
          fun u : ℝ => Real.exp (-1 * u ^ 2) / Real.sqrt Real.pi := by ext u; ring
      rw [this]; exact (integrable_exp_neg_mul_sq one_pos).div_const _
    have hw_one : ∫ u : ℝ, Real.exp (-(u ^ 2)) / Real.sqrt Real.pi = 1 := by
      rw [integral_div]
      have h1 := integral_gaussian 1
      simp only [neg_mul, one_mul, div_one] at h1
      rw [h1, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
    refine tendsto_integral_of_dominated_convergence
      (fun x => (2 * Real.pi * max M 0) * ‖g x‖)
      (fun m => ((continuous_star.comp
        (invFourierLine_continuous (hgm1 m))).mul hgc).aestronglyMeasurable)
      (hg1.norm.const_mul _)
      (fun m => Eventually.of_forall fun x => by
        rw [norm_mul, norm_star, hinv_pt m x, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_assoc]
        have hle_M : ‖∫ u : ℝ, ((Real.exp (-(u ^ 2)) / Real.sqrt Real.pi : ℝ) : ℂ) *
            f (x - 2 * Real.sqrt (1 / ((m : ℝ) + 1)) * u)‖ ≤ max M 0 := by
          refine (norm_integral_le_integral_norm _).trans ?_
          rw [show max M 0 = ∫ u : ℝ, (Real.exp (-(u ^ 2)) / Real.sqrt Real.pi) * max M 0 by
            rw [integral_mul_const, hw_one, one_mul]]
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hw_int.mul_const (max M 0)) (Eventually.of_forall fun u => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left M 0)) (by positivity)
        have hpi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hle_M (norm_nonneg (g x)), norm_nonneg (g x)])
      (Eventually.of_forall fun x => by
        refine (Filter.Tendsto.mul_const (g x) (continuous_star.continuousAt.tendsto.comp ?_))
        simp_rw [hinv_pt _ x]
        refine Filter.Tendsto.const_mul ((2 * Real.pi : ℝ) : ℂ) ?_
        have hfx : f x = ∫ u : ℝ,
            ((Real.exp (-(u ^ 2)) / Real.sqrt Real.pi : ℝ) : ℂ) * f x := by
          have hof : (∫ u : ℝ, ((Real.exp (-(u ^ 2)) / Real.sqrt Real.pi : ℝ) : ℂ)) =
              ((∫ u : ℝ, Real.exp (-(u ^ 2)) / Real.sqrt Real.pi : ℝ) : ℂ) := integral_ofReal
          rw [integral_mul_const, hof, hw_one, Complex.ofReal_one, one_mul]
        conv_rhs => rw [hfx]
        refine tendsto_integral_of_dominated_convergence
          (fun u => (Real.exp (-(u ^ 2)) / Real.sqrt Real.pi) * max M 0)
          (fun m => ((Complex.continuous_ofReal.comp
            ((Real.continuous_exp.comp (continuous_pow 2).neg).div_const _)).mul
            (hfc.comp (continuous_const.sub
              (continuous_const.mul continuous_id)))).aestronglyMeasurable)
          (hw_int.mul_const _)
          (fun m => Eventually.of_forall fun u => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left M 0)) (by positivity))
          (Eventually.of_forall fun u => by
            have hs : Tendsto (fun m : ℕ => Real.sqrt (1 / ((m : ℝ) + 1))) atTop (nhds 0) := by
              rw [show (0 : ℝ) = Real.sqrt 0 by simp]
              exact Real.continuous_sqrt.continuousAt.tendsto.comp
                tendsto_one_div_add_atTop_nhds_zero_nat
            have h0 : Tendsto (fun m : ℕ =>
                x - 2 * Real.sqrt (1 / ((m : ℝ) + 1)) * u) atTop (nhds x) := by
              simpa using tendsto_const_nhds.sub ((hs.const_mul 2).mul_const u)
            exact (hfc.continuousAt.tendsto.comp h0).const_mul _))
  set d := invPlancherelOp (plancherelOp (hf2.toLp f)) - ((2 * Real.pi : ℝ) : ℂ) • hf2.toLp f
  suffices hd : @inner ℂ _ _ d d = 0 from sub_eq_zero.mp (inner_self_eq_zero.mp hd)
  by_contra hne
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr (fun h0 => hne (by simp [h0]))
  obtain ⟨g, hgs, hdist, hgc, _⟩ :=
    (Lp.memLp d).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ε := ENNReal.ofReal (‖d‖ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hpos)).ne'
  set w : Lp ℂ 2 (volume : Measure ℝ) :=
    (hgc.memLp_of_hasCompactSupport (μ := volume) hgs).toLp g
  have hdw0 : @inner ℂ _ _ d w = 0 := by simp [d, w, inner_sub_left, hpair hgc hgs]
  have hnorm_sub : ‖d - w‖ ≤ ‖d‖ / 2 := by
    have h1 : ‖d - w‖ = (eLpNorm ((d : ℝ → ℂ) - g) 2 volume).toReal := by
      rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub d w,
        (hgc.memLp_of_hasCompactSupport (μ := volume) hgs).coeFn_toLp]
        with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]; rfl
    rw [h1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans
      (le_of_eq (ENNReal.toReal_ofReal (half_pos hpos).le))
  have hcs : ‖d‖ ^ 2 ≤ ‖d‖ * (‖d‖ / 2) := by
    have hid : @inner ℂ _ _ d d = @inner ℂ _ _ d (d - w) := by
      rw [inner_sub_right (E := Lp ℂ 2 volume) d d w, hdw0, sub_zero]
    calc ‖d‖ ^ 2 = ‖@inner ℂ _ _ d d‖ := by
            rw [inner_self_eq_norm_sq_to_K]; simp
      _ = ‖@inner ℂ _ _ d (d - w)‖ := by rw [hid]
      _ ≤ ‖d‖ * ‖d - w‖ := norm_inner_le_norm d (d - w)
      _ ≤ ‖d‖ * (‖d‖ / 2) := mul_le_mul_of_nonneg_left hnorm_sub hpos.le
  nlinarith [sq_pos_of_pos hpos]

private theorem invPlancherelOp_comp_plancherelOp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    invPlancherelOp (plancherelOp u) = ((2 * Real.pi : ℝ) : ℂ) • u := by
  set T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    invPlancherelOp.comp plancherelOp - ((2 * Real.pi : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _
  suffices h0 : T u = 0 from sub_eq_zero.mp h0
  by_contra hne
  have hpos : 0 < ‖T u‖ := norm_pos_iff.mpr hne
  have hTpos : 0 < ‖T‖ + 1 := by positivity
  obtain ⟨g, hgs, hdist, hgc, _⟩ :=
    (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ε := ENNReal.ofReal (‖T u‖ / (2 * (‖T‖ + 1))))
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  set w : Lp ℂ 2 (volume : Measure ℝ) :=
    (hgc.memLp_of_hasCompactSupport (μ := volume) hgs).toLp g
  have hTw : T w = 0 := by
    change invPlancherelOp (plancherelOp w) - ((2 * Real.pi : ℝ) : ℂ) • w = 0
    exact sub_eq_zero.mpr (invPlancherelOp_comp_cc hgc hgs)
  have hsub : ‖u - w‖ ≤ ‖T u‖ / (2 * (‖T‖ + 1)) := by
    have h1 : ‖u - w‖ = (eLpNorm ((u : ℝ → ℂ) - g) 2 volume).toReal := by
      rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u w,
        (hgc.memLp_of_hasCompactSupport (μ := volume) hgs).coeFn_toLp]
        with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]; rfl
    rw [h1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans
      (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
  have hlt : ‖T u‖ ≤ ‖T u‖ / 2 := by
    calc ‖T u‖ = ‖T (u - w)‖ := by rw [map_sub, hTw, sub_zero]
      _ ≤ ‖T‖ * ‖u - w‖ := T.le_opNorm (u - w)
      _ ≤ (‖T‖ + 1) * (‖T u‖ / (2 * (‖T‖ + 1))) :=
          mul_le_mul (by linarith) hsub (norm_nonneg _) hTpos.le
      _ = ‖T u‖ / 2 := by field_simp [hTpos.ne']
  linarith

private theorem plancherelOp_comp_invPlancherelOp (v : Lp ℂ 2 (volume : Measure ℝ)) :
    plancherelOp (invPlancherelOp v) = ((2 * Real.pi : ℝ) : ℂ) • v := by
  calc plancherelOp (invPlancherelOp v)
      = plancherelOp (reflectLp (plancherelOp v)) := rfl
    _ = invPlancherelOp (plancherelOp v) := reflectLp_plancherelOp _
    _ = ((2 * Real.pi : ℝ) : ℂ) • v := invPlancherelOp_comp_plancherelOp v

private theorem plancherelOp_inner (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    @inner ℂ _ _ (plancherelOp u) (plancherelOp v) =
      ((2 * Real.pi : ℝ) : ℂ) * @inner ℂ _ _ u v := by
  rw [plancherelOp_adjoint, invPlancherelOp_comp_plancherelOp, inner_smul_right]

private theorem plancherelOp_norm_sq (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖plancherelOp u‖ ^ 2 = 2 * Real.pi * ‖u‖ ^ 2 := by
  have h := congr_arg Complex.re (plancherelOp_inner u u)
  simp only [inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  exact_mod_cast h

private instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem circle_integral_haar (G : AddCircle (2 * Real.pi) → ℝ) :
      ∫ t : AddCircle (2 * Real.pi), G t ∂AddCircle.haarAddCircle =
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (-Real.pi) Real.pi,
        G (θ : AddCircle (2 * Real.pi)) := by
  have hvol : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure (AddCircle (2 * Real.pi))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul]
  rw [hvol, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) G
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hend, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hpre
  exact hpre.symm

private theorem fourier_neg_two_pi (n : ℤ) (θ : ℝ) :
    (@fourier (2 * Real.pi) (-n)) (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (-Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast; field_simp [hpi]

private theorem fourier_pos_two_pi (n : ℤ) (θ : ℝ) :
    (@fourier (2 * Real.pi) n) (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) := by
  simpa using fourier_neg_two_pi (-n) θ

private theorem circle_mk_image_null {s : Set ℝ} (hs : volume s = 0) :
    (volume : Measure (AddCircle (2 * Real.pi)))
      ((QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) '' s) = 0 := by
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  refine nonpos_iff_eq_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact le_top
  obtain ⟨s', hss', hs'm, hs'0⟩ := exists_measurable_superset_of_null hs
  obtain ⟨V, hs'V, hVo, _, hVd⟩ :=
    hs'm.exists_isOpen_sdiff_lt (μ := volume) (by rw [hs'0]; exact ENNReal.zero_ne_top) hε.ne'
  have hVlt : volume V < ε := by
    calc volume V ≤ volume (V \ s') + volume s' :=
          (measure_mono fun x hx =>
            (Classical.em (x ∈ s')).elim Or.inr fun h => Or.inl ⟨hx, h⟩).trans
          (measure_union_le _ _)
      _ < ε := by rwa [hs'0, add_zero]
  have hsV : s ⊆ V := hss'.trans hs'V
  have hqo : IsOpen ((QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) '' V) :=
    QuotientAddGroup.isOpenMap_coe V hVo
  refine (measure_mono (Set.image_mono hsV)).trans (le_trans ?_ hVlt.le)
  have hmk_m : Measurable (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) :=
    AddCircle.measurable_mk'
  rw [← hmp.map_eq, Measure.map_apply hmk_m hqo.measurableSet,
    Measure.restrict_apply (hqo.measurableSet.preimage hmk_m)]
  set J : Set ℝ := Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)
  have hcov : ((QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) ⁻¹'
      ((QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) '' V)) ∩ J ⊆
      ⋃ k : ℤ, ((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ⁻¹' V) ∩ J := by
    rintro θ ⟨⟨v, hv, hmk⟩, hθJ⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmk
    obtain ⟨k, hk⟩ := hmk
    refine Set.mem_iUnion.mpr ⟨-k, ?_, hθJ⟩
    have : θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) = v := by
      rw [zsmul_eq_mul] at hk; push_cast; linarith
    change θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) ∈ V; rwa [this]
  refine (measure_mono hcov).trans ((measure_iUnion_le _).trans ?_)
  have hdisj : Pairwise fun k l : ℤ => Disjoint
      ((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ''
        (((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ⁻¹' V) ∩ J))
      ((fun x : ℝ => x + (l : ℝ) * (2 * Real.pi)) ''
        (((fun x : ℝ => x + (l : ℝ) * (2 * Real.pi)) ⁻¹' V) ∩ J)) := by
    intro k l hkl
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ⟨_, haJ⟩, rfl⟩ ⟨b, ⟨_, hbJ⟩, heq⟩
    have hdiff : |((k : ℝ) - (l : ℝ))| * (2 * Real.pi) < 2 * Real.pi := by
      have hab : |b - a| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith [haJ.1, haJ.2, hbJ.1, hbJ.2]
      have h1 : ((k : ℝ) - (l : ℝ)) * (2 * Real.pi) = b - a := by linarith
      rwa [← h1, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hab
    have hklt : |(k : ℝ) - (l : ℝ)| < 1 := by
      nlinarith [Real.pi_pos]
    have hkne : (1 : ℝ) ≤ |(k : ℝ) - (l : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |k - l| := Int.one_le_abs (sub_ne_zero.mpr hkl)
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|k - l| : ℤ) : ℝ) := Int.cast_le.mpr h1
      simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using h2
    linarith
  have hmeas_im : ∀ k : ℤ, MeasurableSet
      ((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ''
        (((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ⁻¹' V) ∩ J)) := fun k => by
    have heq : ((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ''
        (((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ⁻¹' V) ∩ J)) =
        V ∩ ((fun x : ℝ => x - (k : ℝ) * (2 * Real.pi)) ⁻¹' J) := by
      ext y; constructor
      · rintro ⟨a, ⟨haV, haJ⟩, rfl⟩; exact ⟨haV, by simpa using haJ⟩
      · rintro ⟨hyV, hyJ⟩
        exact ⟨y - (k : ℝ) * (2 * Real.pi), ⟨by simpa using hyV, hyJ⟩, by ring⟩
    rw [heq]
    exact hVo.measurableSet.inter (measurableSet_Ioc.preimage (measurable_id.sub_const _))
  have hvol_eq : ∀ k : ℤ,
      volume (((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ⁻¹' V) ∩ J) =
      volume ((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ''
        (((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ⁻¹' V) ∩ J)) := fun k => by
    have h1 : (fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ''
        (((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ⁻¹' V) ∩ J) =
        (fun x : ℝ => x + (-((k : ℝ) * (2 * Real.pi)))) ⁻¹'
        (((fun x : ℝ => x + (k : ℝ) * (2 * Real.pi)) ⁻¹' V) ∩ J) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]; constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro hy
        exact ⟨y - (k : ℝ) * (2 * Real.pi), by simpa [sub_eq_add_neg] using hy, by ring⟩
    rw [h1, measure_preimage_add_right]
  simp_rw [hvol_eq]
  rw [← measure_iUnion hdisj hmeas_im]
  refine measure_mono ?_
  rintro _ ⟨_, ⟨k, rfl⟩, a, ⟨haV, _⟩, rfl⟩
  exact haV

private theorem circle_liftIoc_memLp {F : ℝ → ℂ}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
      MemLp (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) F) 2 AddCircle.haarAddCircle := by
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  set J : Set ℝ := Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)
  set G : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) (-Real.pi) F
  have hFJ : MemLp F 2 (volume.restrict J) := by simpa only [J, hend] using hF
  have hcomp : (G ∘ (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))) =ᵐ[
      volume.restrict J] F :=
    (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => AddCircle.liftIoc_coe_apply hθ
  have hcomp_lp : MemLp (G ∘ (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))) 2
      (volume.restrict J) := hFJ.ae_eq hcomp.symm
  have haesm : AEStronglyMeasurable G (volume : Measure (AddCircle (2 * Real.pi))) := by
    obtain ⟨F₀, hF₀m, hF₀ae⟩ := hFJ.1
    set G₀ : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) (-Real.pi) F₀
    have hG₀m : StronglyMeasurable G₀ := by
      refine Measurable.stronglyMeasurable fun s hs => ?_
      set U : Set (AddCircle (2 * Real.pi)) := {((-Real.pi : ℝ) : AddCircle (2 * Real.pi))}ᶜ
      have hUo : IsOpen U := isClosed_singleton.isOpen_compl
      have hsplit : G₀ ⁻¹' s = ((G₀ ⁻¹' s) ∩ U) ∪
          ((G₀ ⁻¹' s) ∩ {((-Real.pi : ℝ) : AddCircle (2 * Real.pi))}) := by
        ext t; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, U,
          Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun h => if ht : t = ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) then
            Or.inr ⟨h, ht⟩ else Or.inl ⟨h, ht⟩,
          fun h => h.elim And.left And.left⟩
      rw [hsplit]; refine MeasurableSet.union ?_ ?_
      · have himg : (G₀ ⁻¹' s) ∩ U = (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) ''
            ((F₀ ⁻¹' s) ∩ Set.Ioo (-Real.pi) (-Real.pi + 2 * Real.pi)) := by
          ext t; constructor
          · rintro ⟨hts, htU⟩
            obtain ⟨⟨θ, hθ⟩, rfl⟩ :=
              (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm.surjective t
            have hval : G₀ (θ : AddCircle (2 * Real.pi)) = F₀ θ :=
              AddCircle.liftIoc_coe_apply hθ
            change G₀ (θ : AddCircle (2 * Real.pi)) ∈ s at hts
            rw [hval] at hts
            have hne : θ ≠ -Real.pi + 2 * Real.pi := fun he => htU (by
              change (θ : AddCircle (2 * Real.pi)) = ((-Real.pi : ℝ) : AddCircle (2 * Real.pi))
              rw [he, AddCircle.coe_add_period])
            exact ⟨θ, ⟨hts, hθ.1, lt_of_le_of_ne hθ.2 hne⟩, rfl⟩
          · rintro ⟨θ, ⟨hθs, hθ1, hθ2⟩, rfl⟩
            have hθ : θ ∈ J := ⟨hθ1, hθ2.le⟩
            refine ⟨by
              change AddCircle.liftIoc (2 * Real.pi) (-Real.pi) F₀ ↑θ ∈ s
              rwa [AddCircle.liftIoc_coe_apply hθ], ?_⟩
            intro heq
            change (θ : AddCircle (2 * Real.pi)) =
              ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) at heq
            rw [← AddCircle.coe_add_period (2 * Real.pi) (-Real.pi)] at heq
            have h1 : (⟨θ, hθ⟩ : J) = ⟨-Real.pi + 2 * Real.pi,
                ⟨by linarith [Real.pi_pos], le_rfl⟩⟩ :=
              (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm.injective heq
            exact hθ2.ne (congr_arg Subtype.val h1)
        rw [himg]
        have hloc_homeo : ∀ S : Set ℝ, S ⊆ Set.Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) →
            MeasurableSet S →
            MeasurableSet ((QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) '' S) := by
          intro S hS hSm
          have hgen : MeasurableSpace.generateFrom
              {W : Set ℝ | IsOpen W ∧ W ⊆ Set.Ioo (-Real.pi) (-Real.pi + 2 * Real.pi)} ≤
              (inferInstance : MeasurableSpace ℝ) :=
            MeasurableSpace.generateFrom_le fun W hW => hW.1.measurableSet
          clear hgen
          set I1 := Set.Ioo (-Real.pi) (-Real.pi + 2 * Real.pi)
          have hinj_I1 : Set.InjOn (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) I1 :=
            fun a ha b hb hab => congr_arg Subtype.val
              (@Function.Injective.eq_iff _ _ (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm
                (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm.injective
                ⟨a, ha.1, ha.2.le⟩ ⟨b, hb.1, hb.2.le⟩ |>.mp hab)
          let ms : MeasurableSpace I1 :=
            { MeasurableSet' := fun A => MeasurableSet
                ((QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) '' (Subtype.val '' A))
              measurableSet_empty := by simp
              measurableSet_compl := fun A hA => by
                have hdiff : (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) ''
                    (Subtype.val '' Aᶜ) =
                    ((QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) '' I1) \
                    ((QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) ''
                      (Subtype.val '' A)) := by
                  ext t; constructor
                  · rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩
                    refine ⟨⟨x.1, x.2, rfl⟩, ?_⟩
                    rintro ⟨b, ⟨y, hy, rfl⟩, hmk⟩
                    exact hx (Subtype.ext (hinj_I1 x.2 y.2 hmk.symm) ▸ hy)
                  · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
                    exact ⟨a, ⟨⟨a, ha⟩, fun hc => hnot ⟨a, ⟨⟨a, ha⟩, hc, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                rw [hdiff]
                exact (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet.diff hA
              measurableSet_iUnion := fun f hf => by
                rw [Set.image_iUnion, Set.image_iUnion]; exact MeasurableSet.iUnion hf }
          have hle : (Subtype.instMeasurableSpace : MeasurableSpace I1) ≤ ms := by
            rw [show (Subtype.instMeasurableSpace : MeasurableSpace I1) = borel I1 from
              BorelSpace.measurable_eq]
            refine MeasurableSpace.generateFrom_le fun A hA => ?_
            obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hA
            change MeasurableSet ((QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) ''
              (Subtype.val '' (Subtype.val ⁻¹' W : Set I1)))
            rw [Subtype.image_preimage_coe I1 W]
            exact (QuotientAddGroup.isOpenMap_coe _ (isOpen_Ioo.inter hWo)).measurableSet
          have hA : @MeasurableSet I1 Subtype.instMeasurableSpace
              (Subtype.val ⁻¹' S : Set I1) :=
            measurable_subtype_coe hSm
          have hres : MeasurableSet ((QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) ''
              (Subtype.val '' (Subtype.val ⁻¹' S : Set I1))) := hle _ hA
          rwa [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hS] at hres
        exact hloc_homeo _ Set.inter_subset_right ((hF₀m.measurable hs).inter measurableSet_Ioo)
      · by_cases hm : ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) ∈ G₀ ⁻¹' s
        · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hm)]
          exact isClosed_singleton.measurableSet
        · rw [show (G₀ ⁻¹' s) ∩ {((-Real.pi : ℝ) : AddCircle (2 * Real.pi))} = ∅ by
            ext t; simp only [Set.mem_inter_iff, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and]; rintro h rfl; exact hm h]
          exact MeasurableSet.empty
    refine ⟨G₀, hG₀m, ?_⟩
    have hbad0 : volume {θ ∈ J | F θ ≠ F₀ θ} = 0 := by
      have h0 : (volume.restrict J) {θ : ℝ | F θ ≠ F₀ θ} = 0 := ae_iff.mp hF₀ae
      rw [Measure.restrict_apply' measurableSet_Ioc] at h0
      have hset : {θ : ℝ | θ ∈ J ∧ F θ ≠ F₀ θ} = {θ : ℝ | F θ ≠ F₀ θ} ∩ J := by
        ext θ; exact and_comm
      rwa [hset]
    refine measure_mono_null (fun t ht => ?_) (circle_mk_image_null hbad0)
    obtain ⟨⟨θ, hθ⟩, rfl⟩ := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).symm.surjective t
    refine ⟨θ, ⟨hθ, fun heq => ht ?_⟩, rfl⟩
    change AddCircle.liftIoc (2 * Real.pi) (-Real.pi) F ↑θ =
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) F₀ ↑θ
    rw [AddCircle.liftIoc_coe_apply hθ, AddCircle.liftIoc_coe_apply hθ, heq]
  have hvol : MemLp G 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
    ⟨haesm, by rw [← eLpNorm_comp_measurePreserving haesm hmp]; exact hcomp_lp.2⟩
  have hhaar : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure (AddCircle (2 * Real.pi))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul]
  rw [hhaar]
  exact hvol.smul_measure (ENNReal.inv_ne_top.mpr (by positivity))

private theorem circle_parseval_Ioc {F : ℝ → ℂ}
    (hFm : AEStronglyMeasurable F (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    (hFsq : IntegrableOn (fun θ : ℝ => ‖F θ‖ ^ 2) (Set.Ioc (-Real.pi) Real.pi) volume) :
    HasSum (fun n : ℤ => ‖∫ θ in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * F θ‖ ^ 2)
      (2 * Real.pi * ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F θ‖ ^ 2) := by
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hFlp : MemLp F 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (memLp_two_iff_integrable_sq_norm hFm).mpr hFsq
  set G : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) (-Real.pi) F
  have hGlp : MemLp G 2 AddCircle.haarAddCircle := circle_liftIoc_memLp hFlp
  have hfc : ∀ n : ℤ, fourierCoeff (hGlp.toLp G : AddCircle (2 * Real.pi) → ℂ) (-n) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ θ in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * F θ := by
    intro n
    have hfc0 : fourierCoeff (hGlp.toLp G : AddCircle (2 * Real.pi) → ℂ) (-n) =
        fourierCoeff G (-n) := by
      rw [fourierCoeff_eq_intervalIntegral _ (-n) (-Real.pi),
        fourierCoeff_eq_intervalIntegral G (-n) (-Real.pi)]
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      have hv : (hGlp.toLp G : AddCircle (2 * Real.pi) → ℂ) =ᵐ[volume] G := by
        have h0 := ae_iff.mp hGlp.coeFn_toLp
        rw [Filter.EventuallyEq, ae_iff, AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply,
          smul_eq_mul, h0, mul_zero]
      have hloc := (AddCircle.measurePreserving_mk (2 * Real.pi)
        (-Real.pi)).quasiMeasurePreserving.ae hv
      rw [ae_restrict_iff' measurableSet_Ioc] at hloc
      filter_upwards [hloc] with θ hθ hmem
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hmem
      rw [hθ hmem]
    rw [hfc0, fourierCoeff_eq_intervalIntegral G (-n) (-Real.pi),
      hend, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    have hθ' : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by rwa [hend]
    rw [neg_neg, fourier_pos_two_pi, smul_eq_mul]
    exact congr_arg _ (AddCircle.liftIoc_coe_apply hθ')
  have hsum := hasSum_sq_fourierCoeff (hGlp.toLp G)
  have hsum_neg : HasSum (fun n : ℤ =>
      ‖fourierCoeff (hGlp.toLp G : AddCircle (2 * Real.pi) → ℂ) (-n)‖ ^ 2)
      (∫ t : AddCircle (2 * Real.pi),
        ‖(hGlp.toLp G : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle) :=
    (Equiv.neg ℤ).hasSum_iff.mpr hsum
  have hrhs : (∫ t : AddCircle (2 * Real.pi),
        ‖(hGlp.toLp G : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F θ‖ ^ 2 := by
    have h1 : (∫ t : AddCircle (2 * Real.pi),
          ‖(hGlp.toLp G : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∫ t : AddCircle (2 * Real.pi), ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle :=
      integral_congr_ae (hGlp.coeFn_toLp.mono fun _ h => by dsimp only; rw [h])
    rw [h1, circle_integral_haar]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    have hθ' : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by rwa [hend]
    dsimp only [G]; rw [AddCircle.liftIoc_coe_apply hθ']
  rw [hrhs] at hsum_neg
  have hmul := hsum_neg.mul_left ((2 * Real.pi) ^ 2)
  have hterm : ∀ n : ℤ,
      (2 * Real.pi) ^ 2 * ‖fourierCoeff (hGlp.toLp G : AddCircle (2 * Real.pi) → ℂ) (-n)‖ ^ 2 =
      ‖∫ θ in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * F θ‖ ^ 2 := by
    intro n
    rw [hfc n, norm_mul, norm_inv]
    have h2pi : ‖((2 : ℂ) * (Real.pi : ℂ))‖ = 2 * Real.pi := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2pi]; field_simp [Real.pi_pos.ne']
  have hval : (2 * Real.pi) ^ 2 * ((2 * Real.pi)⁻¹ *
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F θ‖ ^ 2) =
      2 * Real.pi * ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F θ‖ ^ 2 := by
    field_simp [Real.pi_pos.ne']
  simpa only [hterm, hval] using hmul

private theorem circle_parseval_parity_Ioo {F : ℝ → ℂ}
    (hFm : AEStronglyMeasurable F
      (volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))))
    (hFsq : IntegrableOn (fun θ : ℝ => ‖F θ‖ ^ 2)
      (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) volume) :
    let c : ℤ → ℂ := fun n => ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * F θ
    let E : ℝ := ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖F θ‖ ^ 2
    HasSum (fun n : ℤ => ‖c n‖ ^ 2) (2 * Real.pi * E) ∧
      HasSum (fun m : ℤ => ‖c (2 * m + 1)‖ ^ 2) (Real.pi * E) ∧
      HasSum (fun m : ℤ => ‖c (2 * m)‖ ^ 2) (Real.pi * E) := by
  intro c E
  have hsub : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ⊆ Set.Ioc (-Real.pi) Real.pi := by
    intro θ hθ; constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  set Fext : ℝ → ℂ := Set.indicator (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) F
  have hFext_m : AEStronglyMeasurable Fext (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hFm).restrict
  have hFext_sq : IntegrableOn (fun θ : ℝ => ‖Fext θ‖ ^ 2)
      (Set.Ioc (-Real.pi) Real.pi) volume := by
    have heq : (fun θ : ℝ => ‖Fext θ‖ ^ 2) =
        Set.indicator (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (fun θ => ‖F θ‖ ^ 2) := by
      ext θ; by_cases h : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
      · simp [Fext, Set.indicator_of_mem h]
      · simp [Fext, Set.indicator_of_notMem h]
    rw [heq]
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr hFsq).integrableOn
  have hc_eq : ∀ n : ℤ,
      (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fext θ) = c n := by
    intro n
    change (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fext θ) =
      ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * F θ
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    by_cases h : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    · rw [Set.indicator_of_mem (hsub h), Set.indicator_of_mem h]
      simp [Fext, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      by_cases h2 : θ ∈ Set.Ioc (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem h2]; simp [Fext, Set.indicator_of_notMem h]
      · rw [Set.indicator_of_notMem h2]
  have hE_eq : (∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖Fext θ‖ ^ 2) = E := by
    change (∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖Fext θ‖ ^ 2) =
      ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖F θ‖ ^ 2
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    by_cases h : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    · rw [Set.indicator_of_mem (hsub h), Set.indicator_of_mem h]
      simp [Fext, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      by_cases h2 : θ ∈ Set.Ioc (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem h2]; simp [Fext, Set.indicator_of_notMem h]
      · rw [Set.indicator_of_notMem h2]
  have hfull : HasSum (fun n : ℤ => ‖c n‖ ^ 2) (2 * Real.pi * E) := by
    simpa only [hc_eq, hE_eq] using circle_parseval_Ioc hFext_m hFext_sq
  set sh : ℝ → ℝ := fun θ => if θ ≤ 0 then θ + Real.pi else θ - Real.pi
  set Fsh : ℝ → ℂ := fun θ => Fext (sh θ)
  have hsh_disj : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, Fext θ = 0 ∨ Fsh θ = 0 := by
    intro θ hθ
    by_cases h : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    · right; dsimp only [Fsh, Fext, sh]
      refine Set.indicator_of_notMem (f := F) fun hc => ?_
      by_cases h0 : θ ≤ 0
      · simp only [if_pos h0, Set.mem_Ioo] at hc; linarith [h.1, hc.2, Real.pi_pos]
      · simp only [if_neg h0, Set.mem_Ioo] at hc; linarith [h.2, hc.1, Real.pi_pos]
    · left; exact Set.indicator_of_notMem h F
  have hFsh_m : AEStronglyMeasurable Fsh (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    have hpart : Set.Ioc (-Real.pi) Real.pi =
        Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) Real.pi_pos.le).symm
    have h1 : AEStronglyMeasurable Fext volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hFm
    have hm1 : AEStronglyMeasurable Fsh (volume.restrict (Set.Ioc (-Real.pi) 0)) :=
      ((h1.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume Real.pi).quasiMeasurePreserving).restrict).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => by simp [Fsh, sh, hθ.2])
    have hm2 : AEStronglyMeasurable Fsh (volume.restrict (Set.Ioc 0 Real.pi)) :=
      ((h1.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume Real.pi).quasiMeasurePreserving).restrict).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => by
          simp [Fsh, sh, not_le.mpr hθ.1])
    rw [hpart]; exact aestronglyMeasurable_union_iff.mpr ⟨hm1, hm2⟩
  have hFsh_sq : IntegrableOn (fun θ : ℝ => ‖Fsh θ‖ ^ 2)
      (Set.Ioc (-Real.pi) Real.pi) volume ∧
      (∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖Fsh θ‖ ^ 2) = E := by
    have hpart : Set.Ioc (-Real.pi) Real.pi =
        Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) Real.pi_pos.le).symm
    have hdisj : Disjoint (Set.Ioc (-Real.pi) (0 : ℝ)) (Set.Ioc 0 Real.pi) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have h1 : Integrable (fun θ : ℝ => ‖Fext θ‖ ^ 2) volume := by
      have : (fun θ : ℝ => ‖Fext θ‖ ^ 2) =
          Set.indicator (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (fun θ => ‖F θ‖ ^ 2) := by
        ext θ; by_cases h : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) <;>
          simp [Fext, h]
      rw [this]; exact (integrable_indicator_iff measurableSet_Ioo).mpr hFsq
    have hi1 : IntegrableOn (fun θ : ℝ => ‖Fsh θ‖ ^ 2) (Set.Ioc (-Real.pi) 0) volume :=
      (h1.comp_add_right Real.pi).integrableOn.congr_fun
        (fun θ hθ => by simp [Fsh, sh, hθ.2]) measurableSet_Ioc
    have hi2 : IntegrableOn (fun θ : ℝ => ‖Fsh θ‖ ^ 2) (Set.Ioc 0 Real.pi) volume :=
      (h1.comp_sub_right Real.pi).integrableOn.congr_fun
        (fun θ hθ => by simp [Fsh, sh, not_le.mpr hθ.1]) measurableSet_Ioc
    refine ⟨hpart ▸ hi1.union hi2, ?_⟩
    rw [hpart, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
    have he1 : (∫ θ in Set.Ioc (-Real.pi) 0, ‖Fsh θ‖ ^ 2) =
        ∫ θ in Set.Ioc 0 Real.pi, ‖Fext θ‖ ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioc
          (fun θ hθ => show ‖Fsh θ‖ ^ 2 = ‖Fext (θ + Real.pi)‖ ^ 2 by simp [Fsh, sh, hθ.2]),
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_comp_add_right (fun θ => ‖Fext θ‖ ^ 2) Real.pi,
        show -Real.pi + Real.pi = (0 : ℝ) by ring, show 0 + Real.pi = Real.pi by ring,
        intervalIntegral.integral_of_le Real.pi_pos.le]
    have he2 : (∫ θ in Set.Ioc 0 Real.pi, ‖Fsh θ‖ ^ 2) =
        ∫ θ in Set.Ioc (-Real.pi) 0, ‖Fext θ‖ ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioc
          (fun θ hθ => show ‖Fsh θ‖ ^ 2 = ‖Fext (θ - Real.pi)‖ ^ 2 by
            simp [Fsh, sh, not_le.mpr hθ.1]),
        ← intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_comp_sub_right (fun θ => ‖Fext θ‖ ^ 2) Real.pi,
        show 0 - Real.pi = -Real.pi by ring, show Real.pi - Real.pi = (0 : ℝ) by ring,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rw [he1, he2, add_comm, ← setIntegral_union hdisj measurableSet_Ioc
      (hFext_sq.mono_set (hpart ▸ Set.subset_union_left))
      (hFext_sq.mono_set (hpart ▸ Set.subset_union_right)), ← hpart, hE_eq]
  have hc_sh : ∀ n : ℤ,
      (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fsh θ) =
      ((-1 : ℂ) ^ n) * c n := by
    intro n
    have hpart : Set.Ioc (-Real.pi) Real.pi =
        Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) Real.pi_pos.le).symm
    have hdisj : Disjoint (Set.Ioc (-Real.pi) (0 : ℝ)) (Set.Ioc 0 Real.pi) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hFl1 : Integrable Fext volume := by
      rw [show Fext = Set.indicator (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) F from rfl,
        integrable_indicator_iff measurableSet_Ioo]
      exact ((memLp_two_iff_integrable_sq_norm hFm).mpr hFsq).integrable one_le_two
    have hexp_pm : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ θ : ℝ,
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * ((θ + s * Real.pi : ℝ) : ℂ)) =
          ((-1 : ℂ) ^ n) * Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) := by
      intro s hs θ
      have hsplit : Complex.I * ((n : ℝ) : ℂ) * ((θ + s * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * ((s : ℂ) * ((Real.pi : ℂ) * Complex.I)) +
            Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ) := by push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul]
      congr 2
      rcases hs with rfl | rfl
      · simp [Complex.exp_pi_mul_I]
      · push_cast; rw [neg_one_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    have hgi : Integrable (fun θ : ℝ =>
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fext θ) volume :=
      hFl1.norm.mono' ((Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul
          Complex.continuous_ofReal)).aestronglyMeasurable.mul hFl1.aestronglyMeasurable)
        (Eventually.of_forall fun θ => by rw [norm_mul, norm_cexp_I_mul_mul, one_mul])
    have hi1 : IntegrableOn (fun θ : ℝ =>
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fsh θ)
        (Set.Ioc (-Real.pi) 0) volume :=
      (hgi.norm.comp_add_right Real.pi).integrableOn.mono'
        (((Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
          Complex.continuous_ofReal)).aestronglyMeasurable.restrict).mul
          (hFsh_m.mono_set (hpart ▸ Set.subset_union_left)))
        ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => by
          dsimp only [Fsh, sh]
          rw [if_pos hθ.2, norm_mul, norm_mul, norm_cexp_I_mul_mul, norm_cexp_I_mul_mul])
    have hi2 : IntegrableOn (fun θ : ℝ =>
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fsh θ)
        (Set.Ioc 0 Real.pi) volume :=
      (hgi.norm.comp_sub_right Real.pi).integrableOn.mono'
        (((Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
          Complex.continuous_ofReal)).aestronglyMeasurable.restrict).mul
          (hFsh_m.mono_set (hpart ▸ Set.subset_union_right)))
        ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => by
          dsimp only [Fsh, sh]
          rw [if_neg (not_le.mpr hθ.1), norm_mul, norm_mul,
            norm_cexp_I_mul_mul, norm_cexp_I_mul_mul])
    rw [hpart, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
    have he1 : (∫ θ in Set.Ioc (-Real.pi) 0,
          Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fsh θ) =
        ((-1 : ℂ) ^ n) * ∫ θ in Set.Ioc 0 Real.pi,
          Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fext θ := by
      have hcon : ∀ θ ∈ Set.Ioc (-Real.pi) (0 : ℝ),
          Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fsh θ =
          ((-1 : ℂ) ^ n) * (Complex.exp (Complex.I * ((n : ℝ) : ℂ) *
            ((θ + Real.pi : ℝ) : ℂ)) * Fext (θ + Real.pi)) := by
        intro θ hθ
        dsimp only [Fsh, sh]; rw [if_pos hθ.2]
        have h := hexp_pm (-1) (Or.inr rfl) (θ + Real.pi)
        have harg : θ + Real.pi + -1 * Real.pi = θ := by ring
        rw [harg] at h; rw [h, mul_assoc]
      rw [setIntegral_congr_fun measurableSet_Ioc hcon, integral_const_mul,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_comp_add_right
          (fun θ : ℝ => Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fext θ) Real.pi,
        show -Real.pi + Real.pi = (0 : ℝ) by ring, show 0 + Real.pi = Real.pi by ring,
        intervalIntegral.integral_of_le Real.pi_pos.le]
    have he2 : (∫ θ in Set.Ioc 0 Real.pi,
          Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fsh θ) =
        ((-1 : ℂ) ^ n) * ∫ θ in Set.Ioc (-Real.pi) 0,
          Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fext θ := by
      have hcon : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
          Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fsh θ =
          ((-1 : ℂ) ^ n) * (Complex.exp (Complex.I * ((n : ℝ) : ℂ) *
            ((θ - Real.pi : ℝ) : ℂ)) * Fext (θ - Real.pi)) := by
        intro θ hθ
        dsimp only [Fsh, sh]; rw [if_neg (not_le.mpr hθ.1)]
        have h := hexp_pm 1 (Or.inl rfl) (θ - Real.pi)
        have harg : θ - Real.pi + 1 * Real.pi = θ := by ring
        rw [harg] at h; rw [h, mul_assoc]
      rw [setIntegral_congr_fun measurableSet_Ioc hcon, integral_const_mul,
        ← intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_comp_sub_right
          (fun θ : ℝ => Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fext θ) Real.pi,
        show 0 - Real.pi = -Real.pi by ring, show Real.pi - Real.pi = (0 : ℝ) by ring,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rw [he1, he2, ← mul_add, add_comm, ← setIntegral_union hdisj measurableSet_Ioc
      (hgi.integrableOn.mono_set (hpart ▸ Set.subset_union_left))
      (hgi.integrableOn.mono_set (hpart ▸ Set.subset_union_right)), ← hpart, hc_eq]
  have hparity : ∀ (εs : ℂ), ‖εs‖ = 1 →
      HasSum (fun n : ℤ => ‖((1 + εs * (-1 : ℂ) ^ n) / 2) * c n‖ ^ 2) (Real.pi * E) := by
    intro εs hεs
    set H : ℝ → ℂ := fun θ => (Fext θ + εs * Fsh θ) / 2
    have hHm : AEStronglyMeasurable H (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ((hFext_m.add (hFsh_m.const_mul εs)).mul_const ((2 : ℂ)⁻¹)).congr
        (Eventually.of_forall fun θ => (div_eq_mul_inv _ (2 : ℂ)).symm)
    have hHnorm : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi,
        ‖H θ‖ ^ 2 = (‖Fext θ‖ ^ 2 + ‖Fsh θ‖ ^ 2) / 4 := by
      intro θ hθ
      rcases hsh_disj θ hθ with h0 | h0
      · dsimp only [H]; rw [h0, zero_add, norm_div, norm_mul, hεs, one_mul,
          Complex.norm_ofNat, div_pow]; norm_num
      · dsimp only [H]; rw [h0, mul_zero, add_zero, norm_div, Complex.norm_ofNat, div_pow]; norm_num
    have hHsq : IntegrableOn (fun θ : ℝ => ‖H θ‖ ^ 2) (Set.Ioc (-Real.pi) Real.pi) volume :=
      IntegrableOn.congr_fun ((hFext_sq.add hFsh_sq.1).div_const 4)
        (fun θ hθ => (hHnorm θ hθ).symm) measurableSet_Ioc
    have hHint : (∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖H θ‖ ^ 2) = E / 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioc hHnorm, integral_div,
        integral_add hFext_sq hFsh_sq.1, hE_eq, hFsh_sq.2]; ring
    have hFl1 : IntegrableOn Fext (Set.Ioc (-Real.pi) Real.pi) volume :=
      ((memLp_two_iff_integrable_sq_norm hFext_m).mpr hFext_sq).integrable one_le_two
    have hFshl1 : IntegrableOn Fsh (Set.Ioc (-Real.pi) Real.pi) volume :=
      ((memLp_two_iff_integrable_sq_norm hFsh_m).mpr hFsh_sq.1).integrable one_le_two
    have hHc : ∀ n : ℤ,
        (∫ θ in Set.Ioc (-Real.pi) Real.pi,
          Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * H θ) =
        ((1 + εs * (-1 : ℂ) ^ n) / 2) * c n := by
      intro n
      have hiA : IntegrableOn (fun θ : ℝ =>
          Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fext θ)
          (Set.Ioc (-Real.pi) Real.pi) volume :=
        hFl1.norm.mono' (((Complex.continuous_exp.comp
          ((continuous_const.mul continuous_const).mul
            Complex.continuous_ofReal)).aestronglyMeasurable.restrict).mul hFext_m)
          (Eventually.of_forall fun θ => by rw [norm_mul, norm_cexp_I_mul_mul, one_mul])
      have hiB : IntegrableOn (fun θ : ℝ =>
          Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fsh θ)
          (Set.Ioc (-Real.pi) Real.pi) volume :=
        hFshl1.norm.mono' (((Complex.continuous_exp.comp
          ((continuous_const.mul continuous_const).mul
            Complex.continuous_ofReal)).aestronglyMeasurable.restrict).mul hFsh_m)
          (Eventually.of_forall fun θ => by rw [norm_mul, norm_cexp_I_mul_mul, one_mul])
      have hsp : ∀ θ : ℝ, Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * H θ =
          (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fext θ) +
            (εs / 2) * (Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * Fsh θ) := by
        intro θ; dsimp only [H]; ring
      simp_rw [hsp]
      have hadd := integral_add (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
        (hiA.const_mul (1 / 2 : ℂ)) (hiB.const_mul (εs / 2))
      rw [hadd, integral_const_mul, integral_const_mul, hc_eq, hc_sh]; ring
    have hp := circle_parseval_Ioc hHm hHsq
    rw [hHint, show 2 * Real.pi * (E / 2) = Real.pi * E by ring] at hp
    simpa only [hHc] using hp
  have heven_all := hparity 1 norm_one
  have hodd_all := hparity (-1) (by simp)
  have heven : HasSum (fun m : ℤ => ‖c (2 * m)‖ ^ 2) (Real.pi * E) := by
    have hinj : Function.Injective (fun m : ℤ => 2 * m) := fun a b h => by dsimp only at h; omega
    have hcomp := (hinj.hasSum_iff (f := fun n : ℤ =>
      ‖((1 + 1 * (-1 : ℂ) ^ n) / 2) * c n‖ ^ 2) ?_).mpr heven_all
    swap
    · intro n hn
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact False.elim (hn ⟨m, two_mul m⟩)
      · have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
          rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
        simp [hpow]
    · refine hcomp.congr_fun fun m => ?_
      dsimp only [Function.comp_def]
      have hpow : (-1 : ℂ) ^ (2 * m) = 1 := by rw [zpow_mul]; norm_num
      rw [hpow]; norm_num
  have hodd : HasSum (fun m : ℤ => ‖c (2 * m + 1)‖ ^ 2) (Real.pi * E) := by
    have hinj : Function.Injective (fun m : ℤ => 2 * m + 1) := fun a b h => by
      dsimp only at h; omega
    have hcomp := (hinj.hasSum_iff (f := fun n : ℤ =>
      ‖((1 + (-1 : ℂ) * (-1 : ℂ) ^ n) / 2) * c n‖ ^ 2) ?_).mpr hodd_all
    swap
    · intro n hn
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hpow : (-1 : ℂ) ^ (m + m) = 1 := by
          rw [show m + m = 2 * m from (two_mul m).symm, zpow_mul]; norm_num
        simp [hpow]
      · exact False.elim (hn ⟨m, rfl⟩)
    · refine hcomp.congr_fun fun m => ?_
      dsimp only [Function.comp_def]
      have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
      rw [hpow]; norm_num
  exact ⟨hfull, hodd, heven⟩

private noncomputable def arctanPhaseWeight (R : ℝ) (n : ℤ) (k : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((n : ℝ) : ℂ) * ((Real.arctan (k / R) : ℝ) : ℂ)) *
    ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)⁻¹

private theorem norm_arctanPhaseWeight (R : ℝ) (n : ℤ) (k : ℝ) :
    ‖arctanPhaseWeight R n k‖ = (Real.sqrt (1 + k ^ 2 / R ^ 2))⁻¹ := by
  unfold arctanPhaseWeight
  have h1 : Complex.I * ((n : ℝ) : ℂ) * ((Real.arctan (k / R) : ℝ) : ℂ) =
      (((n : ℝ) * Real.arctan (k / R) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem arctanPhaseWeight_l2 {R : ℝ} (hR : 0 < R) (n : ℤ) :
    MemLp (arctanPhaseWeight R n) 2 volume ∧
      ∫ k : ℝ, ‖arctanPhaseWeight R n k‖ ^ 2 = R * Real.pi := by
  have hc : Continuous (arctanPhaseWeight R n) := by
    unfold arctanPhaseWeight
    refine (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_const).mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_arctan.comp (continuous_id.div_const R))))).mul
      (Continuous.inv₀ (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.add
          ((continuous_pow 2).div_const (R ^ 2))))) fun k =>
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hsq : ∀ k : ℝ, ‖arctanPhaseWeight R n k‖ ^ 2 = (1 + (k / R) ^ 2)⁻¹ := fun k => by
    rw [norm_arctanPhaseWeight, inv_pow, Real.sq_sqrt (by positivity), div_pow]
  have hderiv : ∀ k : ℝ, HasDerivAt (fun t : ℝ => R * Real.arctan (t / R))
      ((1 + (k / R) ^ 2)⁻¹) k := fun k => by
    have h1 := ((Real.hasDerivAt_arctan (k / R)).comp k
      ((hasDerivAt_id k).div_const R)).const_mul R
    have heq : (1 + (k / R) ^ 2)⁻¹ = R * (1 / (1 + (k / R) ^ 2) * (1 / R)) := by
      field_simp [hR.ne']
    rw [heq]; exact h1
  have ht_top : Tendsto (fun t : ℝ => R * Real.arctan (t / R)) atTop
      (nhds (R * (Real.pi / 2))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Filter.Tendsto.atTop_div_const hR tendsto_id)).const_mul R
  have ht_bot : Tendsto (fun t : ℝ => R * Real.arctan (t / R)) atBot
      (nhds (R * (-(Real.pi / 2)))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (Filter.Tendsto.atBot_div_const hR tendsto_id)).const_mul R
  have hint : Integrable (fun k : ℝ => (1 + (k / R) ^ 2)⁻¹) volume :=
    (integrable_inv_one_add_sq.comp_div hR.ne').congr
      (Eventually.of_forall fun _ => rfl)
  have hval : ∫ k : ℝ, (1 + (k / R) ^ 2)⁻¹ = R * Real.pi := by
    linarith [integral_of_hasDerivAt_of_tendsto hderiv hint ht_bot ht_top]
  refine ⟨(memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (by simpa only [hsq] using hint), by simpa only [hsq] using hval⟩

private noncomputable def fourierCayleySeq (R : ℝ) (g : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ k : ℝ, g k * arctanPhaseWeight R n k

private theorem fourierCayley_isometry_and_parity {R : ℝ} (hR : 0 < R) {g : ℝ → ℂ}
    (hg : MemLp g 2 volume) :
    HasSum (fun n : ℤ => ‖fourierCayleySeq R g n‖ ^ 2)
        (2 * Real.pi * R * ∫ k : ℝ, ‖g k‖ ^ 2) ∧
      HasSum (fun m : ℤ => ‖fourierCayleySeq R g (2 * m + 1)‖ ^ 2)
        (Real.pi * R * ∫ k : ℝ, ‖g k‖ ^ 2) ∧
      HasSum (fun m : ℤ => ‖fourierCayleySeq R g (2 * m)‖ ^ 2)
        (Real.pi * R * ∫ k : ℝ, ‖g k‖ ^ 2) := by
  set I0 : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  set φ : ℝ → ℝ := fun θ => R * Real.tan θ
  set φ' : ℝ → ℝ := fun θ => R / Real.cos θ ^ 2
  have hderiv : ∀ θ ∈ I0, HasDerivWithinAt φ (φ' θ) I0 θ := fun θ hθ => by
    simpa [φ, φ', div_eq_mul_inv] using
      ((Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo hθ).ne').const_mul R).hasDerivWithinAt
  have hinj : Set.InjOn φ I0 := fun a ha b hb hab =>
    Real.strictMonoOn_tan.injOn ha hb (mul_left_cancel₀ hR.ne' hab)
  have himg : φ '' I0 = Set.univ := by
    ext k; simp only [Set.mem_image, Set.mem_univ, iff_true]
    exact ⟨Real.arctan (k / R),
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩,
      by simp [φ, Real.tan_arctan, mul_div_cancel₀ k hR.ne']⟩
  set F : ℝ → ℂ := fun θ => ((Real.sqrt R / Real.cos θ : ℝ) : ℂ) * g (R * Real.tan θ)
  have hgsq : Integrable (fun k : ℝ => ‖g k‖ ^ 2) volume := hg.integrable_norm_pow (by norm_num)
  have hFnorm : ∀ θ ∈ I0, ‖F θ‖ ^ 2 = |φ' θ| * ‖g (φ θ)‖ ^ 2 := fun θ hθ => by
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    dsimp only [F, φ, φ']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      abs_of_pos (by positivity), mul_pow, div_pow, Real.sq_sqrt hR.le]
  have hFsq : IntegrableOn (fun θ : ℝ => ‖F θ‖ ^ 2) I0 volume := by
    have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hderiv hinj (fun k : ℝ => ‖g k‖ ^ 2)).mp
      (by rw [himg]; exact integrableOn_univ.mpr hgsq)
    exact hi.congr_fun (fun θ hθ => by
      change |φ' θ| * ‖g (φ θ)‖ ^ 2 = ‖F θ‖ ^ 2; exact (hFnorm θ hθ).symm) measurableSet_Ioo
  have hE : (∫ θ in I0, ‖F θ‖ ^ 2) = ∫ k : ℝ, ‖g k‖ ^ 2 := by
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun k : ℝ => ‖g k‖ ^ 2)
    change (∫ k in φ '' I0, ‖g k‖ ^ 2) = _ at hcov
    rw [himg, Measure.restrict_univ] at hcov
    rw [hcov]; exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ => hFnorm θ hθ
  have hFm : AEStronglyMeasurable F (volume.restrict I0) := by
    have hqmp : Measure.QuasiMeasurePreserving φ (volume.restrict I0) volume := by
      have hmtan : Measurable φ :=
        measurable_const.mul ((funext Real.tan_eq_sin_div_cos : Real.tan = _) ▸
          (Real.continuous_sin.measurable.div Real.continuous_cos.measurable))
      refine ⟨hmtan, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
      have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
        (Set.indicator s (fun _ => (1 : ℝ)))
      change (∫ k in φ '' I0, _) = _ at h1
      rw [himg, Measure.restrict_univ, integral_indicator hs,
        show (∫ _ in s, (1 : ℝ)) = 0 by rw [setIntegral_const, Measure.real_def, hs0]; simp] at h1
      have hi : IntegrableOn (fun θ : ℝ => |φ' θ| • Set.indicator s (fun _ => (1 : ℝ)) (φ θ))
          I0 volume :=
        (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj
          (Set.indicator s (fun _ => (1 : ℝ)))).mp
          (by rw [himg, integrableOn_univ, integrable_indicator_iff hs]
              exact integrableOn_const (by rw [hs0]; exact ENNReal.zero_ne_top))
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun θ => show (0 : ℝ) ≤ |φ' θ| • s.indicator (fun _ => (1 : ℝ)) (φ θ)
          from mul_nonneg (abs_nonneg _) (Set.indicator_apply_nonneg fun _ => zero_le_one))
        hi).mp h1.symm
      rw [Measure.map_apply hmtan hs, Measure.restrict_apply (hmtan hs)]
      refine measure_mono_null (fun θ hmem => ?_)
        (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hae0))
      intro hθ
      have hval : |φ' θ| * s.indicator (fun _ => (1 : ℝ)) (φ θ) = 0 := hθ hmem.2
      rw [Set.indicator_of_mem (show φ θ ∈ s from hmem.1), mul_one] at hval
      exact (abs_pos.mpr
        (div_pos hR (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hmem.2))).ne').ne' hval
    have hc1 : ContinuousOn (fun θ : ℝ => ((Real.sqrt R / Real.cos θ : ℝ) : ℂ)) I0 :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.div (Real.continuous_cos.continuousOn)
          fun θ hθ => (Real.cos_pos_of_mem_Ioo hθ).ne')
    exact (hc1.aestronglyMeasurable measurableSet_Ioo).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
  have hc_eq : ∀ n : ℤ, fourierCayleySeq R g n =
      ((Real.sqrt R : ℝ) : ℂ) * ∫ θ in I0,
        Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * F θ := by
    intro n; unfold fourierCayleySeq
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun k : ℝ => g k * arctanPhaseWeight R n k)
    rw [himg, Measure.restrict_univ] at hcov
    rw [hcov, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    dsimp only [F, φ, φ', arctanPhaseWeight]
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have hdiv : R * Real.tan θ / R = Real.tan θ := mul_div_cancel_left₀ _ hR.ne'
    have hsq : (R * Real.tan θ) ^ 2 / R ^ 2 = Real.tan θ ^ 2 := by field_simp [hR.ne']
    have hsec : Real.sqrt (1 + Real.tan θ ^ 2) = (Real.cos θ)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (sq_pos_of_pos hc).ne',
        add_comm (Real.cos θ ^ 2), Real.sin_sq_add_cos_sq, one_div,
        Real.sqrt_inv, Real.sqrt_sq hc.le]
    have hat : Real.arctan (Real.tan θ) = θ := Real.arctan_tan hθ.1 hθ.2
    rw [abs_of_pos (div_pos hR (sq_pos_of_pos hc)), Complex.real_smul,
      hdiv, hat, hsq, hsec, Complex.ofReal_inv, inv_inv]
    have hsr : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR.le
    have hcc : ((Real.cos θ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have halg : ((R / Real.cos θ ^ 2 : ℝ) : ℂ) * (Real.cos θ : ℂ) =
        ((Real.sqrt R : ℝ) : ℂ) * ((Real.sqrt R / Real.cos θ : ℝ) : ℂ) := by
      have h1 : (R / Real.cos θ ^ 2) * Real.cos θ = Real.sqrt R * (Real.sqrt R / Real.cos θ) := by
        have hco : Real.cos θ ≠ 0 := hc.ne'
        rw [← mul_div_assoc, ← sq, Real.sq_sqrt hR.le]; field_simp [hco]
      exact_mod_cast h1
    calc ((R / Real.cos θ ^ 2 : ℝ) : ℂ) *
            (g (R * Real.tan θ) *
              (Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * (Real.cos θ : ℂ)))
        = (((R / Real.cos θ ^ 2 : ℝ) : ℂ) * (Real.cos θ : ℂ)) *
            Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * g (R * Real.tan θ) := by ring
      _ = ((Real.sqrt R : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) *
              (((Real.sqrt R / Real.cos θ : ℝ) : ℂ) * g (R * Real.tan θ))) := by
            rw [halg]; ring
  obtain ⟨h1, h2, h3⟩ := circle_parseval_parity_Ioo hFm hFsq
  rw [hE] at h1 h2 h3
  have hnorm_c : ∀ n : ℤ, ‖fourierCayleySeq R g n‖ ^ 2 =
      R * ‖∫ θ in I0, Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (θ : ℂ)) * F θ‖ ^ 2 := by
    intro n
    rw [hc_eq n, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hR.le]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hnorm_c, show R * (2 * Real.pi * ∫ k : ℝ, ‖g k‖ ^ 2) =
      2 * Real.pi * R * ∫ k : ℝ, ‖g k‖ ^ 2 by ring] using h1.mul_left R
  · simpa only [hnorm_c, show R * (Real.pi * ∫ k : ℝ, ‖g k‖ ^ 2) =
      Real.pi * R * ∫ k : ℝ, ‖g k‖ ^ 2 by ring] using h2.mul_left R
  · simpa only [hnorm_c, show R * (Real.pi * ∫ k : ℝ, ‖g k‖ ^ 2) =
      Real.pi * R * ∫ k : ℝ, ‖g k‖ ^ 2 by ring] using h3.mul_left R

private noncomputable def oscillatoryFactor (R z x : ℝ) : ℂ :=
  Filter.limUnder Filter.atTop fun M : ℝ =>
    ∫ k in (-M)..M,
      Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ) +
        Complex.I * ((z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
      ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)⁻¹

private noncomputable def integralKernel (G : ℝ → ℂ) (R z x : ℝ) : ℂ :=
  (G x - G z) * oscillatoryFactor R z x

private def HasOperatorNormBound (G : ℝ → ℂ) (R B : ℝ) : Prop :=
  0 ≤ B ∧
    ∀ f : ℝ → ℂ, MeasureTheory.MemLp f 2 MeasureTheory.volume →
      Summable (fun n : ℤ =>
        ‖∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x‖ ^ 2) ∧
      (1 / R) *
        (∑' n : ℤ,
          ‖∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x‖ ^ 2) ≤
        B ^ 2 * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal ^ 2

private noncomputable def operatorNorm (G : ℝ → ℂ) (R : ℝ) : ℝ :=
  sInf {B : ℝ | HasOperatorNormBound G R B}

private noncomputable def cayleyArctanSeq (R : ℝ) (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x : ℝ, oscillatoryFactor R ((n : ℝ) / R) x * f x

private noncomputable def unitPhi (n : ℤ) (u : ℝ) : ℂ :=
  arctanPhaseWeight 1 n u

private noncomputable def unitPhiDeriv (n : ℤ) (u : ℝ) : ℂ :=
  unitPhi n u * ((Complex.I * (n : ℂ) - (u : ℂ)) * (((1 + u ^ 2 : ℝ) : ℂ))⁻¹)

private noncomputable def unitPhiDeriv2 (n : ℤ) (u : ℝ) : ℂ :=
  unitPhi n u *
    (((Complex.I * (n : ℂ) - (u : ℂ)) ^ 2 -
        ((1 + u ^ 2 : ℝ) : ℂ) - 2 * (u : ℂ) * (Complex.I * (n : ℂ) - (u : ℂ))) *
      ((((1 + u ^ 2) ^ 2 : ℝ) : ℂ))⁻¹)

private theorem unitPhi_eq (n : ℤ) (u : ℝ) :
    unitPhi n u =
      Complex.exp (Complex.I * (n : ℂ) * (Real.arctan u : ℂ)) *
        ((Real.sqrt (1 + u ^ 2) : ℝ) : ℂ)⁻¹ := by
  simp [unitPhi, arctanPhaseWeight]

private theorem norm_unitPhi (n : ℤ) (u : ℝ) :
    ‖unitPhi n u‖ = (Real.sqrt (1 + u ^ 2))⁻¹ := by
  simpa [unitPhi] using norm_arctanPhaseWeight 1 n u

private theorem hasDerivAt_unitPhi (n : ℤ) (u : ℝ) :
    HasDerivAt (unitPhi n) (unitPhiDeriv n u) u := by
  have hs_pos : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hsq_pos : (0 : ℝ) < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hs_pos
  have hd_exp : HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * (n : ℂ) * (Real.arctan t : ℂ)))
      (Complex.exp (Complex.I * (n : ℂ) * (Real.arctan u : ℂ)) *
        (Complex.I * (n : ℂ) * (((1 + u ^ 2 : ℝ) : ℂ))⁻¹)) u := by
    have h1 := ((Real.hasDerivAt_arctan u).ofReal_comp).const_mul (Complex.I * (n : ℂ))
    exact ((Complex.hasDerivAt_exp _).comp u h1).congr_deriv (by push_cast; ring)
  have hd_inv : HasDerivAt (fun t : ℝ => ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)⁻¹)
      (-((u : ℂ) * (((Real.sqrt (1 + u ^ 2) : ℝ) : ℂ))⁻¹ *
        (((1 + u ^ 2 : ℝ) : ℂ))⁻¹)) u := by
    have hpoly : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add 1
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2))
        (u / Real.sqrt (1 + u ^ 2)) u :=
      (hpoly.sqrt hs_pos.ne').congr_deriv (by ring)
    have hinv_r : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2))⁻¹)
        (-(u * (Real.sqrt (1 + u ^ 2))⁻¹ * (1 + u ^ 2)⁻¹)) u := by
      refine (hsqrt.fun_inv hsq_pos.ne').congr_deriv ?_
      have hss : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hs_pos.le
      rw [hss]; field_simp [hsq_pos.ne', hs_pos.ne']
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_neg,
      Complex.ofReal_mul] using hinv_r.ofReal_comp
  have hfn : unitPhi n = fun t =>
      Complex.exp (Complex.I * (n : ℂ) * (Real.arctan t : ℂ)) *
        ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)⁻¹ := funext (unitPhi_eq n)
  rw [hfn]
  refine (hd_exp.mul hd_inv).congr_deriv ?_
  unfold unitPhiDeriv; rw [unitPhi_eq]; ring

private theorem hasDerivAt_unitPhiDeriv (n : ℤ) (u : ℝ) :
    HasDerivAt (unitPhiDeriv n) (unitPhiDeriv2 n u) u := by
  have hs_pos : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hs_c : ((1 + u ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hd_num : HasDerivAt (fun t : ℝ => Complex.I * (n : ℂ) - (t : ℂ)) (-1) u := by
    simpa using (hasDerivAt_id u).ofReal_comp.const_sub (Complex.I * (n : ℂ))
  have hd_den : HasDerivAt (fun t : ℝ => (((1 + t ^ 2 : ℝ) : ℂ))⁻¹)
      (-(2 * (u : ℂ)) * ((((1 + u ^ 2) ^ 2 : ℝ) : ℂ))⁻¹) u := by
    have hpoly : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add 1
    have hp : HasDerivAt (fun t : ℝ => (1 + t ^ 2)⁻¹) (-(2 * u) / (1 + u ^ 2) ^ 2) u :=
      hpoly.fun_inv hs_pos.ne'
    simpa only [Function.comp_def, Complex.ofReal_inv, div_eq_mul_inv, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat] using hp.ofReal_comp
  refine ((hasDerivAt_unitPhi n u).mul (hd_num.mul hd_den)).congr_deriv ?_
  dsimp only [Pi.mul_apply]; unfold unitPhiDeriv2 unitPhiDeriv
  push_cast; field_simp [hs_c]; ring

private theorem norm_unitPhiDeriv_le (n : ℤ) (u : ℝ) :
    ‖unitPhiDeriv n u‖ ≤ (|(n : ℝ)| + 1) * (1 + u ^ 2)⁻¹ := by
  have hs : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hsq : (0 : ℝ) < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hs
  unfold unitPhiDeriv
  rw [norm_mul, norm_mul, norm_unitPhi, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  have hnum : ‖Complex.I * (n : ℂ) - (u : ℂ)‖ ≤ (|(n : ℝ)| + 1) * Real.sqrt (1 + u ^ 2) := by
    have h1 : ‖Complex.I * (n : ℂ) - (u : ℂ)‖ ≤ |(n : ℝ)| + |u| :=
      (norm_sub_le _ _).trans (by simp [Complex.norm_real])
    have hu : |u| ≤ Real.sqrt (1 + u ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have h1s : 1 ≤ Real.sqrt (1 + u ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg u])
    nlinarith [abs_nonneg (n : ℝ)]
  calc (Real.sqrt (1 + u ^ 2))⁻¹ * (‖Complex.I * (n : ℂ) - (u : ℂ)‖ * (1 + u ^ 2)⁻¹)
      ≤ (Real.sqrt (1 + u ^ 2))⁻¹ *
          (((|(n : ℝ)| + 1) * Real.sqrt (1 + u ^ 2)) * (1 + u ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hs.le))
          (inv_nonneg.mpr hsq.le)
    _ = (|(n : ℝ)| + 1) * (1 + u ^ 2)⁻¹ := by field_simp [hsq.ne']

private theorem norm_unitPhiDeriv2_le (n : ℤ) (u : ℝ) :
    ‖unitPhiDeriv2 n u‖ ≤ ((|(n : ℝ)| + 2) ^ 2) * (1 + u ^ 2)⁻¹ := by
  have hs : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have h1s : (Real.sqrt (1 + u ^ 2))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg u]))
  unfold unitPhiDeriv2
  rw [norm_mul, norm_mul, norm_unitPhi, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  have hiu : ‖Complex.I * (n : ℂ) - (u : ℂ)‖ ≤ |(n : ℝ)| + |u| :=
    (norm_sub_le _ _).trans (by simp [Complex.norm_real])
  have hnum : ‖(Complex.I * (n : ℂ) - (u : ℂ)) ^ 2 -
      ((1 + u ^ 2 : ℝ) : ℂ) - 2 * (u : ℂ) * (Complex.I * (n : ℂ) - (u : ℂ))‖ ≤
      ((|(n : ℝ)| + 2) ^ 2) * (1 + u ^ 2) := by
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have hsq1 : ‖Complex.I * (n : ℂ) - (u : ℂ)‖ ^ 2 ≤ (|(n : ℝ)| + |u|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hiu 2
    have hmul1 : 2 * |u| * ‖Complex.I * (n : ℂ) - (u : ℂ)‖ ≤ 2 * |u| * (|(n : ℝ)| + |u|) :=
      mul_le_mul_of_nonneg_left hiu (by positivity)
    have habs_sq : |u| ^ 2 = u ^ 2 := sq_abs u
    have ham : 2 * |u| * |(n : ℝ)| ≤ |(n : ℝ)| ^ 2 + u ^ 2 := by
      nlinarith [sq_nonneg (|(n : ℝ)| - |u|), habs_sq]
    have hA0 : 0 ≤ |(n : ℝ)| := abs_nonneg _
    have hdiff : (|(n : ℝ)| + 2) ^ 2 * (1 + u ^ 2) -
        ((|(n : ℝ)| + |u|) ^ 2 + (1 + u ^ 2) + 2 * |u| * (|(n : ℝ)| + |u|)) =
        (|(n : ℝ)| ^ 2 * u ^ 2) + 4 * |(n : ℝ)| * (1 + u ^ 2 - |u|) + 3 := by
      rw [← habs_sq]; ring
    have h1u : 0 ≤ 1 + u ^ 2 - |u| := by nlinarith [sq_nonneg (|u| - 1), habs_sq]
    nlinarith [mul_nonneg (sq_nonneg |(n : ℝ)|) (sq_nonneg u), mul_nonneg hA0 h1u]
  calc (Real.sqrt (1 + u ^ 2))⁻¹ *
          (‖(Complex.I * (n : ℂ) - (u : ℂ)) ^ 2 - ((1 + u ^ 2 : ℝ) : ℂ) -
            2 * (u : ℂ) * (Complex.I * (n : ℂ) - (u : ℂ))‖ * ((1 + u ^ 2) ^ 2)⁻¹)
      ≤ 1 * (((( |(n : ℝ)| + 2) ^ 2) * (1 + u ^ 2)) * ((1 + u ^ 2) ^ 2)⁻¹) :=
        mul_le_mul h1s (mul_le_mul_of_nonneg_right hnum (by positivity))
          (by positivity) zero_le_one
    _ = ((|(n : ℝ)| + 2) ^ 2) * (1 + u ^ 2)⁻¹ := by field_simp [hs.ne']

private theorem unitPhiDeriv_integrable (n : ℤ) :
    Integrable (unitPhiDeriv n) volume :=
  (integrable_inv_one_add_sq.const_mul (|(n : ℝ)| + 1)).mono'
    (Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_unitPhiDeriv n u).continuousAt))
    (Eventually.of_forall (norm_unitPhiDeriv_le n))

private theorem unitPhiDeriv2_integrable (n : ℤ) :
    Integrable (unitPhiDeriv2 n) volume :=
  (integrable_inv_one_add_sq.const_mul ((|(n : ℝ)| + 2) ^ 2)).mono'
    (by
      unfold unitPhiDeriv2
      exact ((continuous_iff_continuousAt.mpr fun u =>
        (hasDerivAt_unitPhi n u).continuousAt).mul
        ((((continuous_const.sub Complex.continuous_ofReal).pow 2 |>.sub
          (Complex.continuous_ofReal.comp (continuous_const.add (continuous_pow 2))) |>.sub
          ((continuous_const.mul Complex.continuous_ofReal).mul
            (continuous_const.sub Complex.continuous_ofReal)))).mul
          (Continuous.inv₀ (Complex.continuous_ofReal.comp
            ((continuous_const.add (continuous_pow 2)).pow 2))
            fun u => Complex.ofReal_ne_zero.mpr
              (pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg one_pos
                (sq_nonneg u))))))).aestronglyMeasurable)
    (Eventually.of_forall (norm_unitPhiDeriv2_le n))

private theorem unit_ibp_interval (n : ℤ) {y : ℝ} (hy : y ≠ 0) (a b : ℝ) :
    ∫ u in a..b, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u =
      ((-Complex.I * (y : ℂ))⁻¹) *
        (Complex.exp (-Complex.I * (y : ℂ) * (b : ℂ)) * unitPhi n b -
          Complex.exp (-Complex.I * (y : ℂ) * (a : ℂ)) * unitPhi n a) +
      ((Complex.I * (y : ℂ))⁻¹) *
        ∫ u in a..b, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhiDeriv n u := by
  set α : ℂ := -Complex.I * (y : ℂ)
  have hα : α ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hy)
  have hF : ∀ u : ℝ, HasDerivAt
      (fun t : ℝ => α⁻¹ * Complex.exp (α * (t : ℂ)) * unitPhi n t)
      (Complex.exp (α * (u : ℂ)) * unitPhi n u +
        α⁻¹ * (Complex.exp (α * (u : ℂ)) * unitPhiDeriv n u)) u := fun u => by
    have he : HasDerivAt (fun t : ℝ => α⁻¹ * Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (u : ℂ))) u := by
      have h1 := ((Complex.hasDerivAt_exp (α * (u : ℂ))).comp u
        ((hasDerivAt_id u).ofReal_comp.const_mul α)).const_mul α⁻¹
      exact h1.congr_deriv (by push_cast; field_simp [hα])
    exact (he.mul (hasDerivAt_unitPhi n u)).congr_deriv (by ring)
  have hc1 : Continuous (fun u : ℝ => Complex.exp (α * (u : ℂ)) * unitPhi n u) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_unitPhi n u).continuousAt)
  have hc2 : Continuous (fun u : ℝ => Complex.exp (α * (u : ℂ)) * unitPhiDeriv n u) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_unitPhiDeriv n u).continuousAt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    ((hc1.add (continuous_const.mul hc2)).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable a b)
    (hc2.const_mul α⁻¹ |>.intervalIntegrable a b),
    intervalIntegral.integral_const_mul α⁻¹] at hftc
  have hneg : -(α⁻¹) = (Complex.I * (y : ℂ))⁻¹ := by
    simp only [α, neg_mul, inv_neg, neg_neg]
  calc ∫ u in a..b, Complex.exp (α * (u : ℂ)) * unitPhi n u
      = (α⁻¹ * Complex.exp (α * (b : ℂ)) * unitPhi n b -
          α⁻¹ * Complex.exp (α * (a : ℂ)) * unitPhi n a) +
        (-(α⁻¹)) * ∫ u in a..b, Complex.exp (α * (u : ℂ)) * unitPhiDeriv n u := by
          linear_combination hftc
    _ = _ := by rw [hneg]; ring

private theorem unit_improper_tendsto (n : ℤ) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun M : ℝ =>
      ∫ u in (-M)..M, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u)
      atTop (nhds (((Complex.I * (y : ℂ))⁻¹) *
        ∫ u : ℝ, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhiDeriv n u)) := by
  simp_rw [unit_ibp_interval n hy]
  have hbnd : Tendsto (fun M : ℝ => ((-Complex.I * (y : ℂ))⁻¹) *
      (Complex.exp (-Complex.I * (y : ℂ) * (M : ℂ)) * unitPhi n M -
        Complex.exp (-Complex.I * (y : ℂ) * ((-M : ℝ) : ℂ)) * unitPhi n (-M)))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun M : ℝ => 2 * |y|⁻¹ * M⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
      have hM0 : 0 < M := by linarith
      have hup : ∀ t : ℝ, |t| = M →
          ‖Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) * unitPhi n t‖ ≤ M⁻¹ := by
        intro t ht
        rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul, norm_unitPhi]
        refine inv_anti₀ hM0 ?_
        rw [← ht, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_inv, norm_mul, norm_neg,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsub := (norm_sub_le _ _).trans
        (add_le_add (hup M (abs_of_pos hM0)) (hup (-M) (by rw [abs_neg, abs_of_pos hM0])))
      calc |y|⁻¹ * ‖Complex.exp (-Complex.I * (y : ℂ) * (M : ℂ)) * unitPhi n M -
              Complex.exp (-Complex.I * (y : ℂ) * ((-M : ℝ) : ℂ)) * unitPhi n (-M)‖
          ≤ |y|⁻¹ * (M⁻¹ + M⁻¹) := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = 2 * |y|⁻¹ * M⁻¹ := by ring
    · simpa using tendsto_inv_atTop_zero.const_mul (2 * |y|⁻¹)
  have hint_g : Integrable (fun u : ℝ =>
      Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhiDeriv n u) volume :=
    (unitPhiDeriv_integrable n).norm.mono'
      (((Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul
          Complex.continuous_ofReal)).mul
        (continuous_iff_continuousAt.mpr fun u =>
          (hasDerivAt_unitPhiDeriv n u).continuousAt)).aestronglyMeasurable)
      (Eventually.of_forall fun u => by rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul])
  have hmain := intervalIntegral_tendsto_integral hint_g tendsto_neg_atTop_atBot tendsto_id
  have hsum := hbnd.add (hmain.const_mul ((Complex.I * (y : ℂ))⁻¹))
  rwa [zero_add] at hsum

private theorem oscillatoryFactor_lattice_tendsto {R : ℝ} (hR : 0 < R) (n : ℤ)
    {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun M : ℝ =>
        ∫ k in (-M)..M,
          Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ) +
            Complex.I * ((((n : ℝ) / R) * R * Real.arctan (k / R) : ℝ) : ℂ)) *
          ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)⁻¹)
      atTop (nhds ((R : ℂ) * oscillatoryFactor 1 (n : ℝ) (R * x))) ∧
    oscillatoryFactor R ((n : ℝ) / R) x =
      (R : ℂ) * oscillatoryFactor 1 (n : ℝ) (R * x) := by
  have hRx : R * x ≠ 0 := mul_ne_zero hR.ne' hx
  have h1_int : ∀ u : ℝ,
      Complex.exp (-Complex.I * ((R * x : ℝ) : ℂ) * (u : ℂ) +
        Complex.I * (((n : ℝ) * 1 * Real.arctan (u / 1) : ℝ) : ℂ)) *
        ((Real.sqrt (1 + u ^ 2 / 1 ^ 2) : ℝ) : ℂ)⁻¹ =
      Complex.exp (-Complex.I * ((R * x : ℝ) : ℂ) * (u : ℂ)) * unitPhi n u := fun u => by
    rw [unitPhi_eq, Complex.exp_add, mul_assoc]; simp [mul_assoc]
  have ht1 : Tendsto (fun M : ℝ => ∫ u in (-M)..M,
      Complex.exp (-Complex.I * ((R * x : ℝ) : ℂ) * (u : ℂ)) * unitPhi n u)
      atTop (nhds (oscillatoryFactor 1 (n : ℝ) (R * x))) := by
    have h := unit_improper_tendsto n hRx
    have hl : oscillatoryFactor 1 (n : ℝ) (R * x) =
        ((Complex.I * ((R * x : ℝ) : ℂ))⁻¹) *
          ∫ u : ℝ, Complex.exp (-Complex.I * ((R * x : ℝ) : ℂ) * (u : ℂ)) * unitPhiDeriv n u := by
      unfold oscillatoryFactor; simp_rw [h1_int]; exact h.limUnder_eq
    rwa [hl]
  have hscale : ∀ M : ℝ,
      (∫ k in (-M)..M,
        Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ) +
          Complex.I * ((((n : ℝ) / R) * R * Real.arctan (k / R) : ℝ) : ℂ)) *
        ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)⁻¹) =
      (R : ℂ) * ∫ u in (-(M / R))..(M / R),
        Complex.exp (-Complex.I * ((R * x : ℝ) : ℂ) * (u : ℂ)) * unitPhi n u := fun M => by
    have hsub := intervalIntegral.integral_comp_div
      (fun u : ℝ => Complex.exp (-Complex.I * ((R * x : ℝ) : ℂ) * (u : ℂ)) * unitPhi n u)
      hR.ne' (a := -M) (b := M)
    rw [neg_div, Complex.real_smul] at hsub
    rw [← hsub]; refine intervalIntegral.integral_congr fun k _ => ?_
    rw [unitPhi_eq, ← mul_assoc, ← Complex.exp_add, div_mul_cancel₀ _ hR.ne', div_pow]
    congr 1; congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
  have htR : Tendsto (fun M : ℝ =>
      ∫ k in (-M)..M,
        Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ) +
          Complex.I * ((((n : ℝ) / R) * R * Real.arctan (k / R) : ℝ) : ℂ)) *
        ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)⁻¹)
      atTop (nhds ((R : ℂ) * oscillatoryFactor 1 (n : ℝ) (R * x))) := by
    simp_rw [hscale]
    exact (ht1.comp (Filter.Tendsto.atTop_div_const hR tendsto_id)).const_mul (R : ℂ)
  exact ⟨htR, htR.limUnder_eq⟩

private theorem unitProfile_formula (n : ℤ) {y : ℝ} (hy : y ≠ 0) :
    oscillatoryFactor 1 (n : ℝ) y = ((Complex.I * (y : ℂ))⁻¹) *
      ∫ u : ℝ, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhiDeriv n u := by
  have h1 : ∀ u : ℝ,
      Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ) +
        Complex.I * (((n : ℝ) * 1 * Real.arctan (u / 1) : ℝ) : ℂ)) *
        ((Real.sqrt (1 + u ^ 2 / 1 ^ 2) : ℝ) : ℂ)⁻¹ =
      Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u := fun u => by
    rw [unitPhi_eq, Complex.exp_add, mul_assoc]; simp [mul_assoc]
  unfold oscillatoryFactor; simp_rw [h1]
  exact (unit_improper_tendsto n hy).limUnder_eq

private theorem unitProfile_continuousOn (n : ℤ) :
    ContinuousOn (oscillatoryFactor 1 (n : ℝ)) {y : ℝ | y ≠ 0} := by
  have hc : Continuous (fun y : ℝ =>
      ∫ u : ℝ, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhiDeriv n u) :=
    (fourierLine_continuous (unitPhiDeriv_integrable n)).congr fun y =>
      integral_congr_ae (Eventually.of_forall fun u => by dsimp only; ring)
  refine (ContinuousOn.mul (ContinuousOn.inv₀
    (continuous_const.mul Complex.continuous_ofReal).continuousOn
    fun y hy => mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy))
    hc.continuousOn).congr fun y hy => unitProfile_formula n hy

private theorem unitProfile_real_and_reflect (n : ℤ) {y : ℝ} (hy : y ≠ 0) :
    (oscillatoryFactor 1 (n : ℝ) y).im = 0 ∧
      oscillatoryFactor 1 ((-n : ℤ) : ℝ) y = oscillatoryFactor 1 (n : ℝ) (-y) := by
  have hconj : star (oscillatoryFactor 1 (n : ℝ) y) = oscillatoryFactor 1 (n : ℝ) y := by
    have ht := (oscillatoryFactor_lattice_tendsto one_pos n hy).1
    simp only [div_one, mul_one, one_mul, one_pow, Complex.ofReal_one] at ht
    refine tendsto_nhds_unique (continuous_star.continuousAt.tendsto.comp ht)
      (ht.congr fun M => ?_)
    dsimp only [Function.comp_def]
    symm; change (Complex.conjCLE : ℂ →L[ℝ] ℂ) _ = _
    have hci : IntervalIntegrable (fun k : ℝ =>
        Complex.exp (-Complex.I * (y : ℂ) * (k : ℂ) +
          Complex.I * (((n : ℝ) * Real.arctan k : ℝ) : ℂ)) *
        ((Real.sqrt (1 + k ^ 2) : ℝ) : ℂ)⁻¹) volume (-M) M :=
      (((Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul Real.continuous_arctan)))))).mul
        (Continuous.inv₀ (Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))))
          fun k => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg k))).ne'))).intervalIntegrable _ _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hci]
    change ∫ k in (-M)..M, (starRingEnd ℂ) _ = _
    have hneg := intervalIntegral.integral_comp_neg (a := -M) (b := M) fun k : ℝ =>
      Complex.exp (-Complex.I * (y : ℂ) * (k : ℂ) +
        Complex.I * (((n : ℝ) * Real.arctan k : ℝ) : ℂ)) *
      ((Real.sqrt (1 + k ^ 2) : ℝ) : ℂ)⁻¹
    simp only [neg_neg] at hneg
    rw [← hneg]; refine intervalIntegral.integral_congr fun k _ => ?_
    simp only [map_mul, ← Complex.exp_conj, map_add, map_neg, Complex.conj_I,
      Complex.conj_ofReal, map_inv₀, Real.arctan_neg, even_two.neg_pow]
    congr 1; congr 1; push_cast; ring_nf
  have him : (oscillatoryFactor 1 (n : ℝ) y).im = 0 := by
    have := congr_arg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at this; linarith
  have href : oscillatoryFactor 1 ((-n : ℤ) : ℝ) y = oscillatoryFactor 1 (n : ℝ) (-y) := by
    have ht1 := (oscillatoryFactor_lattice_tendsto one_pos (-n) hy).1
    have ht2 := (oscillatoryFactor_lattice_tendsto one_pos n (neg_ne_zero.mpr hy)).1
    simp only [div_one, mul_one, one_mul, one_pow, Complex.ofReal_one, Int.cast_neg] at ht1 ht2 ⊢
    refine tendsto_nhds_unique ht1 (ht2.congr fun M => ?_)
    have hneg := intervalIntegral.integral_comp_neg (a := -M) (b := M) fun k : ℝ =>
      Complex.exp (-Complex.I * (y : ℂ) * (k : ℂ) +
        Complex.I * ((-(n : ℝ) * Real.arctan k : ℝ) : ℂ)) *
      ((Real.sqrt (1 + k ^ 2) : ℝ) : ℂ)⁻¹
    simp only [neg_neg] at hneg
    rw [← hneg]; refine intervalIntegral.integral_congr fun k _ => ?_
    simp only [Real.arctan_neg, even_two.neg_pow]; congr 1; congr 1; push_cast; ring_nf
  exact ⟨him, href⟩

private theorem unitProfile_decay_bounds (n : ℤ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ y : ℝ, 0 < |y| → |y| ≤ 1 → ‖oscillatoryFactor 1 (n : ℝ) y‖ ≤ C * |y| ^ (-(1 : ℝ) / 4)) ∧
      (∀ y : ℝ, 1 ≤ |y| → ‖oscillatoryFactor 1 (n : ℝ) y‖ ≤ C * (y ^ 2)⁻¹) := by
  set C₁ : ℝ := 16 + 2 * (|(n : ℝ)| + 1)
  set C₂ : ℝ := (|(n : ℝ)| + 2) ^ 2 * Real.pi + 1
  refine ⟨C₁ + C₂, by positivity, fun y hy0 hy1 => ?_, fun y hy1 => ?_⟩
  · have hy : y ≠ 0 := abs_pos.mp hy0
    set A : ℝ := |y|⁻¹
    have hA1 : 1 ≤ A := (one_le_inv₀ hy0).mpr hy1
    have hA0 : 0 < A := by positivity
    have hM_bd : ∀ M : ℝ, A ≤ M →
        ‖∫ u in (-M)..M, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u‖ ≤
          C₁ * |y| ^ (-(1 : ℝ) / 4) := by
      intro M hM
      have hc : Continuous (fun u : ℝ =>
          Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u) :=
        (Complex.continuous_exp.comp
          ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).mul
          (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_unitPhi n u).continuousAt)
      have hsp : (∫ u in (-M)..M,
            Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u) =
          (∫ u in (-M)..(-A), Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u) +
          (∫ u in (-A)..A, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u) +
          (∫ u in A..M, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
            (hc.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
            (hc.intervalIntegrable _ _)]
      have htail : ∀ a b : ℝ, a ≤ b → (A ≤ a ∨ b ≤ -A) →
          ‖∫ u in a..b, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u‖ ≤
            2 + |(n : ℝ)| + 1 := by
        intro a b hab hside
        rw [unit_ibp_interval n hy a b]
        have hpt : ∀ t : ℝ, A ≤ |t| →
            ‖Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) * unitPhi n t‖ ≤ A⁻¹ := fun t ht => by
          rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul, norm_unitPhi]
          refine inv_anti₀ hA0 (ht.trans ?_)
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        have haA : A ≤ |a| := hside.elim (fun ha => by
          rw [abs_of_pos (by linarith)]; exact ha) fun hb => by
          rw [abs_of_neg (by linarith)]; linarith
        have hbA : A ≤ |b| := hside.elim (fun ha => by
          rw [abs_of_pos (by linarith)]; linarith) fun hb => by
          rw [abs_of_neg (by linarith)]; linarith
        have h1 : ‖((-Complex.I * (y : ℂ))⁻¹) *
            (Complex.exp (-Complex.I * (y : ℂ) * (b : ℂ)) * unitPhi n b -
              Complex.exp (-Complex.I * (y : ℂ) * (a : ℂ)) * unitPhi n a)‖ ≤ 2 := by
          rw [norm_mul, norm_inv, norm_mul, norm_neg, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          calc |y|⁻¹ * ‖Complex.exp (-Complex.I * (y : ℂ) * (b : ℂ)) * unitPhi n b -
                  Complex.exp (-Complex.I * (y : ℂ) * (a : ℂ)) * unitPhi n a‖
              ≤ A * (A⁻¹ + A⁻¹) := mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans (add_le_add (hpt b hbA) (hpt a haA))) hA0.le
            _ = 2 := by field_simp [hA0.ne']; ring
        have h2 : ‖((Complex.I * (y : ℂ))⁻¹) *
            ∫ u in a..b, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhiDeriv n u‖ ≤
            |(n : ℝ)| + 1 := by
          rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs,
            intervalIntegral.integral_of_le hab]
          have hinv_int : ∫ u in Set.Ioc a b, (u ^ 2)⁻¹ ≤ A⁻¹ := by
            have hanti : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -t⁻¹) ((u ^ 2)⁻¹) u := by
              intro u hu; rw [Set.uIcc_of_le hab] at hu
              have hu0 : u ≠ 0 := hside.elim (fun ha => by linarith [hu.1])
                (fun hb => by linarith [hu.2])
              exact (hasDerivAt_inv hu0).neg.congr_deriv (by ring)
            have hci : IntervalIntegrable (fun u : ℝ => (u ^ 2)⁻¹) volume a b :=
              (ContinuousOn.inv₀ (continuous_pow 2).continuousOn fun u hu => by
                rw [Set.uIcc_of_le hab] at hu
                exact pow_ne_zero 2 (hside.elim (fun ha => by linarith [hu.1])
                  (fun hb => by linarith [hu.2]))).intervalIntegrable
            rw [← intervalIntegral.integral_of_le hab,
              intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hci]
            rcases hside with ha | hb
            · have hb0 : 0 < b := by linarith
              have ha0 : 0 < a := by linarith
              have : -b⁻¹ - -a⁻¹ ≤ a⁻¹ := by linarith [inv_pos.mpr hb0]
              exact this.trans (inv_anti₀ hA0 ha)
            · have ha0 : a < 0 := by linarith
              have hb0 : b < 0 := by linarith
              have hba : (-b)⁻¹ ≤ A⁻¹ := inv_anti₀ hA0 (by linarith)
              have : -b⁻¹ - -a⁻¹ ≤ (-b)⁻¹ := by
                rw [inv_neg]; linarith [inv_lt_zero.mpr ha0]
              exact this.trans hba
          have hle_i : ‖∫ u in Set.Ioc a b,
              Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhiDeriv n u‖ ≤
              (|(n : ℝ)| + 1) * A⁻¹ := by
            refine (norm_integral_le_integral_norm _).trans ?_
            have hci2 : IntegrableOn (fun u : ℝ => (|(n : ℝ)| + 1) * (u ^ 2)⁻¹)
                (Set.Ioc a b) volume :=
              ((ContinuousOn.inv₀ (continuous_pow 2).continuousOn fun u hu =>
                pow_ne_zero 2 (hside.elim (fun ha => by linarith [hu.1])
                  (fun hb => by linarith [hu.2]))).const_mul _).integrableOn_Icc.mono_set
                Set.Ioc_subset_Icc_self
            refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              hci2 ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_)).trans ?_
            · dsimp only; rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul]
              have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero
                (hside.elim (fun ha => by linarith [hu.1]) (fun hb => by linarith [hu.2]))
              exact (norm_unitPhiDeriv_le n u).trans
                (mul_le_mul_of_nonneg_left (inv_anti₀ hu2 (by linarith)) (by positivity))
            · rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left hinv_int (by positivity)
          calc |y|⁻¹ * ‖∫ u in Set.Ioc a b,
                  Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhiDeriv n u‖
              ≤ A * ((|(n : ℝ)| + 1) * A⁻¹) := mul_le_mul_of_nonneg_left hle_i hA0.le
            _ = |(n : ℝ)| + 1 := by field_simp [hA0.ne']
        exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by linarith))
      have hmid : ‖∫ u in (-A)..A,
          Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u‖ ≤
          12 * A ^ ((1 : ℝ) / 4) := by
        have hdom : ∀ u : ℝ,
            ‖Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u‖ ≤
              (3 / 2 : ℝ) * (1 + |u|) ^ (-(3 : ℝ) / 4) := fun u => by
          rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul, norm_unitPhi]
          have h4 : (1 + |u|) ^ (3 : ℕ) ≤ 4 * (1 + u ^ 2) ^ (2 : ℕ) := by
            rw [← sq_abs u]
            nlinarith [abs_nonneg u, sq_nonneg (|u| ^ 2 - |u| / 2), sq_nonneg (|u| - 1)]
          have hr := Real.rpow_le_rpow (by positivity)
            (show ((1 + |u|) ^ (3 : ℕ) : ℝ) ≤ 4 * ((1 + u ^ 2) ^ (2 : ℕ) : ℝ) by
              exact_mod_cast h4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity),
            show ((3 : ℕ) : ℝ) * (1 / 4) = 3 / 4 by norm_num,
            show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hr
          have h4r : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 / 2 := by
            have := Real.rpow_le_rpow (by norm_num)
              (by norm_num : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ (4 : ℕ)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
          have hle : (1 + |u|) ^ ((3 : ℝ) / 4) ≤ (3 / 2) * Real.sqrt (1 + u ^ 2) :=
            hr.trans (mul_le_mul_of_nonneg_right h4r (Real.sqrt_nonneg _))
          rw [show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by ring, Real.rpow_neg (by positivity),
            inv_eq_one_div, inv_eq_one_div, mul_one_div,
            div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]
          linarith
        have hpos_int : ∫ u in (0 : ℝ)..A, (1 + u) ^ (-(3 : ℝ) / 4) ≤ 4 * A ^ ((1 : ℝ) / 4) := by
          have hd : ∀ u ∈ Set.uIcc (0 : ℝ) A,
              HasDerivAt (fun t : ℝ => 4 * (1 + t) ^ ((1 : ℝ) / 4))
                ((1 + u) ^ (-(3 : ℝ) / 4)) u := fun u hu => by
            rw [Set.uIcc_of_le hA0.le] at hu
            have h1 := (((hasDerivAt_id u).const_add 1).rpow_const (p := (1 : ℝ) / 4)
              (Or.inl (by linarith [hu.1] : (1 + u : ℝ) ≠ 0))).const_mul 4
            exact h1.congr_deriv (by norm_num; ring)
          have hci : IntervalIntegrable (fun u : ℝ => (1 + u) ^ (-(3 : ℝ) / 4)) volume 0 A :=
            (ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
              fun u hu => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos
                (Set.uIcc_of_le hA0.le ▸ hu).1)))
              |>.intervalIntegrable
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
          have hle_2A : (1 + A) ^ ((1 : ℝ) / 4) - 1 ≤ A ^ ((1 : ℝ) / 4) := by
            have hsub_add : ((1 + A) ^ ((1 : ℝ) / 4)) ≤ 1 + A ^ ((1 : ℝ) / 4) := by
              have h4 : 1 + A ≤ (1 + A ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
                have hp : 0 ≤ A ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hA0.le _
                have hp4 : (A ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = A := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num
                nlinarith [sq_nonneg (A ^ ((1 : ℝ) / 4)), hp, hp4]
              have hr := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
              rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hr
            linarith
          have h10 : (1 + (0 : ℝ)) ^ ((1 : ℝ) / 4) = 1 := by norm_num
          linarith
        have hsym : ∫ u in (-A)..A, (1 + |u|) ^ (-(3 : ℝ) / 4) =
            2 * ∫ u in (0 : ℝ)..A, (1 + u) ^ (-(3 : ℝ) / 4) := by
          have hci : ∀ a b : ℝ, IntervalIntegrable
              (fun u : ℝ => (1 + |u|) ^ (-(3 : ℝ) / 4)) volume a b := fun a b =>
            (Continuous.intervalIntegrable (Continuous.rpow_const
              (continuous_const.add continuous_abs)
              fun u => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg u)))) a b)
          rw [← intervalIntegral.integral_add_adjacent_intervals (hci (-A) 0) (hci 0 A)]
          have hneg := intervalIntegral.integral_comp_neg (a := -A) (b := 0)
            (fun u : ℝ => (1 + |u|) ^ (-(3 : ℝ) / 4))
          simp only [neg_zero, neg_neg, abs_neg] at hneg
          rw [hneg, two_mul]; congr 1 <;>
            refine intervalIntegral.integral_congr fun u hu => by
              rw [Set.uIcc_of_le hA0.le] at hu; simp [abs_of_nonneg hu.1]
        refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (Eventually.of_forall fun u _ => hdom u)
          (((Continuous.rpow_const (continuous_const.add continuous_abs) fun u =>
            Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos
              (abs_nonneg u)))).const_mul (3 / 2)).intervalIntegrable (-A) A)).trans ?_
        rw [intervalIntegral.integral_const_mul, hsym]; linarith
      have hA_pow : A ^ ((1 : ℝ) / 4) = |y| ^ (-(1 : ℝ) / 4) := by
        dsimp only [A]
        rw [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le]; ring_nf
      have h1pow : 1 ≤ |y| ^ (-(1 : ℝ) / 4) := by
        rw [← hA_pow]; exact Real.one_le_rpow hA1 (by norm_num)
      rw [hsp]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      have ht1 := htail (-M) (-A) (by linarith) (Or.inr le_rfl)
      have ht2 := htail A M hM (Or.inl le_rfl)
      rw [hA_pow] at hmid
      dsimp only [C₁]
      nlinarith [abs_nonneg (n : ℝ), h1pow]
    have ht := (oscillatoryFactor_lattice_tendsto one_pos n hy).1
    simp only [div_one, one_mul, Complex.ofReal_one] at ht
    have ht' : Tendsto (fun M : ℝ =>
        ‖∫ u in (-M)..M, Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) * unitPhi n u‖)
        atTop (nhds ‖oscillatoryFactor 1 (n : ℝ) y‖) := by
      refine (continuous_norm.continuousAt.tendsto.comp ht).congr fun M => ?_
      dsimp only [Function.comp_def]; congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [unitPhi_eq, Complex.exp_add, mul_assoc]; simp [mul_assoc]
    refine (le_of_tendsto ht' ((eventually_ge_atTop A).mono hM_bd)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 < C₂ by positivity]) (by positivity)
  · have hy : y ≠ 0 := fun h => by norm_num [h] at hy1
    rw [unitProfile_formula n hy]
    set α : ℂ := -Complex.I * (y : ℂ)
    have hα : α ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hy)
    have hibp2 : ∫ u : ℝ, Complex.exp (α * (u : ℂ)) * unitPhiDeriv n u =
        ((Complex.I * (y : ℂ))⁻¹) *
          ∫ u : ℝ, Complex.exp (α * (u : ℂ)) * unitPhiDeriv2 n u := by
      have hstep : ∀ M : ℝ,
          ∫ u in (-M)..M, Complex.exp (α * (u : ℂ)) * unitPhiDeriv n u =
          α⁻¹ * (Complex.exp (α * (M : ℂ)) * unitPhiDeriv n M -
            Complex.exp (α * ((-M : ℝ) : ℂ)) * unitPhiDeriv n (-M)) +
          ((Complex.I * (y : ℂ))⁻¹) *
            ∫ u in (-M)..M, Complex.exp (α * (u : ℂ)) * unitPhiDeriv2 n u := fun M => by
        have hF : ∀ u : ℝ, HasDerivAt
            (fun t : ℝ => α⁻¹ * Complex.exp (α * (t : ℂ)) * unitPhiDeriv n t)
            (Complex.exp (α * (u : ℂ)) * unitPhiDeriv n u +
              α⁻¹ * (Complex.exp (α * (u : ℂ)) * unitPhiDeriv2 n u)) u := fun u => by
          have he : HasDerivAt (fun t : ℝ => α⁻¹ * Complex.exp (α * (t : ℂ)))
              (Complex.exp (α * (u : ℂ))) u := by
            have h1 := ((Complex.hasDerivAt_exp (α * (u : ℂ))).comp u
              ((hasDerivAt_id u).ofReal_comp.const_mul α)).const_mul α⁻¹
            exact h1.congr_deriv (by push_cast; field_simp [hα])
          exact (he.mul (hasDerivAt_unitPhiDeriv n u)).congr_deriv (by ring)
        have hc1 : Continuous (fun u : ℝ => Complex.exp (α * (u : ℂ)) * unitPhiDeriv n u) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_unitPhiDeriv n u).continuousAt)
        have hc2 : Continuous (fun u : ℝ => Complex.exp (α * (u : ℂ)) * unitPhiDeriv2 n u) := by
          unfold unitPhiDeriv2
          exact (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).mul
            ((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_unitPhi n u).continuousAt).mul
              (((continuous_const.sub Complex.continuous_ofReal).pow 2 |>.sub
                (Complex.continuous_ofReal.comp (continuous_const.add (continuous_pow 2))) |>.sub
                ((continuous_const.mul Complex.continuous_ofReal).mul
                  (continuous_const.sub Complex.continuous_ofReal))).mul
                (Continuous.inv₀ (Complex.continuous_ofReal.comp
                  ((continuous_const.add (continuous_pow 2)).pow 2))
                  fun u => Complex.ofReal_ne_zero.mpr (by positivity))))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
          ((hc1.add (continuous_const.mul hc2)).intervalIntegrable (-M) M)
        rw [intervalIntegral.integral_add (hc1.intervalIntegrable (-M) M)
          (hc2.const_mul α⁻¹ |>.intervalIntegrable (-M) M),
          intervalIntegral.integral_const_mul α⁻¹] at hftc
        have hneg : -(α⁻¹) = (Complex.I * (y : ℂ))⁻¹ := by simp [α]
        calc ∫ u in (-M)..M, Complex.exp (α * (u : ℂ)) * unitPhiDeriv n u
            = (α⁻¹ * Complex.exp (α * (M : ℂ)) * unitPhiDeriv n M -
                α⁻¹ * Complex.exp (α * ((-M : ℝ) : ℂ)) * unitPhiDeriv n (-M)) +
              (-(α⁻¹)) * ∫ u in (-M)..M, Complex.exp (α * (u : ℂ)) * unitPhiDeriv2 n u := by
                linear_combination hftc
          _ = _ := by rw [hneg]; ring
      have hi1 : Integrable (fun u : ℝ => Complex.exp (α * (u : ℂ)) * unitPhiDeriv n u) volume :=
        (unitPhiDeriv_integrable n).norm.mono'
          (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (continuous_iff_continuousAt.mpr fun u =>
              (hasDerivAt_unitPhiDeriv n u).continuousAt)).aestronglyMeasurable)
          (Eventually.of_forall fun u => by rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul])
      have hi2 : Integrable (fun u : ℝ => Complex.exp (α * (u : ℂ)) * unitPhiDeriv2 n u) volume :=
        (unitPhiDeriv2_integrable n).norm.mono'
          (((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).mul
            (unitPhiDeriv2_integrable n).aestronglyMeasurable)
          (Eventually.of_forall fun u => by rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul])
      have hb0 : Tendsto (fun M : ℝ => α⁻¹ *
          (Complex.exp (α * (M : ℂ)) * unitPhiDeriv n M -
            Complex.exp (α * ((-M : ℝ) : ℂ)) * unitPhiDeriv n (-M))) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm'
          (a := fun M : ℝ => 2 * ‖α⁻¹‖ * (|(n : ℝ)| + 1) * (1 + M ^ 2)⁻¹) ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with M _
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
          have h1a : ‖Complex.exp (α * (M : ℂ)) * unitPhiDeriv n M‖ ≤
              (|(n : ℝ)| + 1) * (1 + M ^ 2)⁻¹ := by
            rw [norm_mul, show α * (M : ℂ) = -Complex.I * (y : ℂ) * (M : ℂ) from rfl,
              norm_cexp_neg_I_mul_mul, one_mul]; exact norm_unitPhiDeriv_le n M
          have h1b : ‖Complex.exp (α * ((-M : ℝ) : ℂ)) * unitPhiDeriv n (-M)‖ ≤
              (|(n : ℝ)| + 1) * (1 + M ^ 2)⁻¹ := by
            rw [norm_mul, show α * ((-M : ℝ) : ℂ) =
              -Complex.I * (y : ℂ) * ((-M : ℝ) : ℂ) from rfl,
              norm_cexp_neg_I_mul_mul, one_mul]
            simpa only [even_two.neg_pow] using norm_unitPhiDeriv_le n (-M)
          have h1 := (norm_sub_le _ _).trans (add_le_add h1a h1b)
          calc ‖α⁻¹‖ * ‖Complex.exp (α * (M : ℂ)) * unitPhiDeriv n M -
                  Complex.exp (α * ((-M : ℝ) : ℂ)) * unitPhiDeriv n (-M)‖
              ≤ ‖α⁻¹‖ * ((|(n : ℝ)| + 1) * (1 + M ^ 2)⁻¹ + (|(n : ℝ)| + 1) * (1 + M ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = 2 * ‖α⁻¹‖ * (|(n : ℝ)| + 1) * (1 + M ^ 2)⁻¹ := by ring
        · have ht : Tendsto (fun M : ℝ => (1 + M ^ 2)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (Filter.tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num)))
          simpa using ht.const_mul (2 * ‖α⁻¹‖ * (|(n : ℝ)| + 1))
      refine tendsto_nhds_unique
        (intervalIntegral_tendsto_integral hi1 tendsto_neg_atTop_atBot tendsto_id) ?_
      have hsum := hb0.add
        ((intervalIntegral_tendsto_integral hi2 tendsto_neg_atTop_atBot tendsto_id).const_mul
          ((Complex.I * (y : ℂ))⁻¹))
      rw [zero_add] at hsum
      exact hsum.congr fun M => (hstep M).symm
    rw [hibp2, ← mul_assoc, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, ← mul_inv, ← sq, sq_abs]
    have hint_bd : ‖∫ u : ℝ, Complex.exp (α * (u : ℂ)) * unitPhiDeriv2 n u‖ ≤ C₂ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_inv_one_add_sq.const_mul ((|(n : ℝ)| + 2) ^ 2))
        (Eventually.of_forall fun u => by
          dsimp only; rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul]
          exact norm_unitPhiDeriv2_le n u)).trans ?_
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
      dsimp only [C₂]; linarith
    calc (y ^ 2)⁻¹ * ‖∫ u : ℝ, Complex.exp (α * (u : ℂ)) * unitPhiDeriv2 n u‖
        ≤ (y ^ 2)⁻¹ * (C₁ + C₂) :=
          mul_le_mul_of_nonneg_left (by linarith [show 0 < C₁ by positivity]) (by positivity)
      _ = (C₁ + C₂) * (y ^ 2)⁻¹ := mul_comm _ _

private theorem unitProfile_l1_l2 (n : ℤ) :
    Integrable (oscillatoryFactor 1 (n : ℝ)) volume ∧
      MemLp (oscillatoryFactor 1 (n : ℝ)) 2 volume := by
  obtain ⟨C, hC, hnear, hfar⟩ := unitProfile_decay_bounds n
  have haesm : AEStronglyMeasurable (oscillatoryFactor 1 (n : ℝ)) volume := by
    have h0 : volume ({(0 : ℝ)} : Set ℝ) = 0 := by simp
    have hopen : IsOpen ({y : ℝ | y ≠ 0}) := isOpen_ne
    have hm : AEStronglyMeasurable (oscillatoryFactor 1 (n : ℝ))
        (volume.restrict {y : ℝ | y ≠ 0}) :=
      (unitProfile_continuousOn n).aestronglyMeasurable hopen.measurableSet
    have hr : volume.restrict {y : ℝ | y ≠ 0} = volume :=
      Measure.restrict_eq_self_of_ae_mem (by
        rw [ae_iff]; simp)
    rwa [hr] at hm
  have hmaj : ∀ (p : ℝ), p = 1 ∨ p = 2 →
      Integrable (fun y : ℝ => ‖oscillatoryFactor 1 (n : ℝ) y‖ ^ p) volume := by
    intro p hp
    set g : ℝ → ℝ := fun y =>
      if |y| ≤ 1 then (C * |y| ^ (-(1 : ℝ) / 4)) ^ p else (C * (y ^ 2)⁻¹) ^ p
    have hg_near : IntegrableOn (fun y : ℝ => C ^ p * y ^ (-(p / 4)))
        (Set.Ioc (0 : ℝ) 1) volume := by
      refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) ?_).1.const_mul _
      rcases hp with rfl | rfl <;> norm_num
    have hg_far : IntegrableOn (fun y : ℝ => C ^ p * y ^ (-(2 * p)))
        (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by rcases hp with rfl | rfl <;> norm_num)
        zero_lt_one).const_mul _
    have hg_pos : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
      have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hun]; refine IntegrableOn.union ?_ ?_
      · refine hg_near.congr_fun (fun y hy => ?_) measurableSet_Ioc
        dsimp only [g]; rw [abs_of_pos hy.1, if_pos hy.2,
          Real.mul_rpow hC.le (Real.rpow_nonneg hy.1.le _), ← Real.rpow_mul hy.1.le]; ring_nf
      · refine hg_far.congr_fun (fun y hy => ?_) measurableSet_Ioi
        have hy0 : 0 < y := by linarith [hy.out]
        dsimp only [g]; rw [abs_of_pos hy0, if_neg (not_le.mpr hy.out),
          Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast y 2,
          ← Real.rpow_neg hy0.le, ← Real.rpow_mul hy0.le]; ring_nf
    have hg_neg : IntegrableOn g (Set.Iio (0 : ℝ)) volume := by
      have h1 : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) g) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hg_pos
      refine (integrable_indicator_iff measurableSet_Iio).mp
        (h1.comp_neg.congr (Eventually.of_forall fun y => ?_))
      by_cases hy : y < 0
      · have hny : 0 < -y := neg_pos.mpr hy
        change Set.indicator (Set.Ioi (0 : ℝ)) g (-y) = Set.indicator (Set.Iio (0 : ℝ)) g y
        rw [Set.indicator_of_mem (s := Set.Ioi 0) hny,
          Set.indicator_of_mem (s := Set.Iio 0) hy]
        dsimp only [g]; simp [abs_neg]
      · have hny : ¬ (0 < -y) := by linarith
        change Set.indicator (Set.Ioi (0 : ℝ)) g (-y) = Set.indicator (Set.Iio (0 : ℝ)) g y
        rw [Set.indicator_of_notMem (s := Set.Ioi 0) hny,
          Set.indicator_of_notMem (s := Set.Iio 0) hy]
    have hg_all : Integrable g volume := by
      have hr : volume.restrict (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) = volume :=
        Measure.restrict_eq_self_of_ae_mem (by
          rw [ae_iff]
          have : {y : ℝ | y ∉ Set.Iio (0 : ℝ) ∪ Set.Ioi 0} = {0} := by
            ext y; constructor
            · intro hy; change ¬ (y < 0 ∨ 0 < y) at hy
              push Not at hy; exact le_antisymm hy.2 hy.1
            · rintro rfl; simp
          rw [this]; simp)
      simpa only [IntegrableOn, hr] using hg_neg.union hg_pos
    have hm_p : AEStronglyMeasurable (fun y => ‖oscillatoryFactor 1 (n : ℝ) y‖ ^ p) volume := by
      exact (Continuous.rpow_const continuous_id fun _ =>
        Or.inr (by rcases hp with rfl | rfl <;> norm_num)).comp_aestronglyMeasurable haesm.norm
    refine hg_all.mono' hm_p ?_
    have hae_ne : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae_ne] with y hy
    have hp0 : 0 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    dsimp only [g]
    by_cases h1 : |y| ≤ 1
    · rw [if_pos h1]
      exact Real.rpow_le_rpow (norm_nonneg _) (hnear y (abs_pos.mpr hy) h1) hp0
    · rw [if_neg h1]
      exact Real.rpow_le_rpow (norm_nonneg _) (hfar y (not_le.mp h1).le) hp0
  refine ⟨integrable_norm_iff haesm |>.mp ?_,
    (memLp_two_iff_integrable_sq_norm haesm).mpr ?_⟩
  · simpa only [Real.rpow_one] using hmaj 1 (Or.inl rfl)
  · simpa only [Real.rpow_two] using hmaj 2 (Or.inr rfl)

end

section

open MeasureTheory
open scoped Pointwise

private theorem ae_zero_comp_mul {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : f =ᵐ[volume] (0 : ℝ → ℂ)) : (fun x : ℝ => f (R * x)) =ᵐ[volume] 0 := by
  rw [Filter.EventuallyEq, ae_iff] at hf ⊢
  simp only [Pi.zero_apply] at hf ⊢
  have heq : {x : ℝ | f (R * x) ≠ 0} = R⁻¹ • {y : ℝ | f y ≠ 0} := by
    ext x; exact ⟨fun hx => ⟨R * x, hx, by dsimp [smul_eq_mul]; field_simp [hR.ne']⟩,
      fun ⟨y, hy, hxy⟩ => by
        rw [← hxy]; change f (R * (R⁻¹ * y)) ≠ 0; rwa [mul_inv_cancel_left₀ hR.ne']⟩
  rw [heq, Measure.addHaar_smul volume R⁻¹, hf, mul_zero]

end

section

open Filter MeasureTheory Complex Real
open scoped Topology ENNReal

private theorem oscillatoryFactor_eq_plancherel_ae {R : ℝ} (hR : 0 < R) (n : ℤ) :
    oscillatoryFactor R ((n : ℝ) / R) =ᵐ[volume]
      (plancherelOp ((arctanPhaseWeight_l2 hR n).1.toLp (arctanPhaseWeight R n)) : ℝ → ℂ) := by
  have h1 : oscillatoryFactor 1 (n : ℝ) =ᵐ[volume]
      (plancherelOp ((arctanPhaseWeight_l2 one_pos n).1.toLp
        (arctanPhaseWeight 1 n)) : ℝ → ℂ) := by
    set u := (arctanPhaseWeight_l2 one_pos n).1.toLp (arctanPhaseWeight 1 n)
    set v := (unitProfile_l1_l2 n).2.toLp (oscillatoryFactor 1 (n : ℝ))
    suffices hveq : v = plancherelOp u by
      have hc : (v : ℝ → ℂ) =ᵐ[volume] oscillatoryFactor 1 (n : ℝ) :=
        (unitProfile_l1_l2 n).2.coeFn_toLp
      rw [hveq] at hc; exact hc.symm
    have hpair : ∀ {a b : ℝ}, a < b → (0 < a ∨ b < 0) →
        ∫ y in Set.Icc a b, oscillatoryFactor 1 (n : ℝ) y =
          ∫ y in Set.Icc a b, (plancherelOp u : ℝ → ℂ) y := by
      intro a b hab hsep
      set δ : ℝ := if 0 < a then a else -b
      have hδ : 0 < δ := by
        dsimp only [δ]; split_ifs with ha
        · exact ha
        · rcases hsep with ha' | hb'
          · exact absurd ha' ha
          · linarith
      have hy_ge : ∀ y ∈ Set.Icc a b, δ ≤ |y| := fun y hy => by
        dsimp only [δ]; split_ifs with ha
        · rw [abs_of_pos (by linarith [hy.1])]; exact hy.1
        · rcases hsep with ha' | hb'
          · exact absurd ha' ha
          · rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
      set gm : ℕ → ℝ → ℂ := fun m y =>
        fourierLine (Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (unitPhi n)) y
      have hgm_eq : ∀ m y, gm m y =
          ∫ t in (-(m : ℝ))..(m : ℝ),
            Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) * unitPhi n t := fun m y => by
        unfold gm fourierLine
        rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m]),
          ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ Set.Icc (-(m : ℝ)) (m : ℝ)
        · simp only [Set.indicator_of_mem ht, mul_comm, mul_left_comm]
        · simp [Set.indicator_of_notMem ht]
      have hgm_bd : ∀ m : ℕ, 1 ≤ m → ∀ y ∈ Set.Icc a b,
          ‖gm m y‖ ≤ δ⁻¹ * (2 + (|(n : ℝ)| + 1) * Real.pi) := by
        intro m hm y hy
        have hy0 : 0 < |y| := lt_of_lt_of_le hδ (hy_ge y hy)
        rw [hgm_eq, unit_ibp_interval n (abs_pos.mp hy0)]
        have h1' : ‖((-Complex.I * (y : ℂ))⁻¹) *
            (Complex.exp (-Complex.I * (y : ℂ) * ((m : ℝ) : ℂ)) * unitPhi n (m : ℝ) -
              Complex.exp (-Complex.I * (y : ℂ) * ((-(m : ℝ) : ℝ) : ℂ)) * unitPhi n (-(m : ℝ)))‖ ≤
            δ⁻¹ * 2 := by
          rw [norm_mul, norm_inv, norm_mul, norm_neg, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul (inv_anti₀ hδ (hy_ge y hy)) ?_ (norm_nonneg _) (by positivity)
          refine (norm_sub_le _ _).trans ?_
          have hu1 : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) * unitPhi n t‖ ≤ 1 :=
            fun t => by
              rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul, norm_unitPhi]
              exact inv_le_one_of_one_le₀ (by
                exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg t]))
          have ha := hu1 (m : ℝ); have hb := hu1 (-(m : ℝ))
          exact (add_le_add ha hb).trans (show (1 : ℝ) + 1 ≤ 2 by norm_num)
        have h2' : ‖((Complex.I * (y : ℂ))⁻¹) *
            ∫ t in (-(m : ℝ))..(m : ℝ),
              Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) * unitPhiDeriv n t‖ ≤
            δ⁻¹ * ((|(n : ℝ)| + 1) * Real.pi) := by
          rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul (inv_anti₀ hδ (hy_ge y hy)) ?_ (norm_nonneg _) (by positivity)
          rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m])]
          refine (norm_integral_le_integral_norm _).trans ?_
          refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_inv_one_add_sq.const_mul (|(n : ℝ)| + 1)).integrableOn)
            (Eventually.of_forall fun t => by
              dsimp only; rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul]
              exact norm_unitPhiDeriv_le n t)).trans ?_
          refine (setIntegral_le_integral
            (integrable_inv_one_add_sq.const_mul (|(n : ℝ)| + 1))
            (Eventually.of_forall fun _ => by positivity)).trans (le_of_eq ?_)
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
        have hsum_d : δ⁻¹ * 2 + δ⁻¹ * ((|(n : ℝ)| + 1) * Real.pi) =
            δ⁻¹ * (2 + (|(n : ℝ)| + 1) * Real.pi) := by ring
        exact (norm_add_le _ _).trans ((add_le_add h1' h2').trans hsum_d.le)
      have hlhs : Tendsto (fun m : ℕ => ∫ y in Set.Icc a b, gm (m + 1) y) atTop
          (nhds (∫ y in Set.Icc a b, oscillatoryFactor 1 (n : ℝ) y)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun _ => δ⁻¹ * (2 + (|(n : ℝ)| + 1) * Real.pi))
          (fun m => (fourierLine_continuous
            ((trunc_l1_and_l2 u (m + 1)).1.congr ?_)).aestronglyMeasurable.restrict)
          (integrableOn_const (by simp))
          (fun m => (ae_restrict_mem measurableSet_Icc).mono fun y hy =>
            hgm_bd (m + 1) (Nat.le_add_left 1 m) y hy)
          ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
        · filter_upwards [(arctanPhaseWeight_l2 one_pos n).1.coeFn_toLp] with t ht
          set J := Set.Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ)
          by_cases htm : t ∈ J
          · rw [Set.indicator_of_mem htm, Set.indicator_of_mem htm, ht]; rfl
          · rw [Set.indicator_of_notMem htm, Set.indicator_of_notMem htm]
        · have hyne : y ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ (hy_ge y hy))
          have ht := (unit_improper_tendsto n hyne).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          rw [← unitProfile_formula n hyne] at ht
          exact ht.congr fun m => by
            dsimp only [Function.comp_def]; rw [hgm_eq]
      have hrhs : Tendsto (fun m : ℕ => ∫ y in Set.Icc a b, gm (m + 1) y) atTop
          (nhds (∫ y in Set.Icc a b, (plancherelOp u : ℝ → ℂ) y)) := by
        have hwl : MemLp (Set.indicator (Set.Icc a b) (fun _ : ℝ => (1 : ℂ))) 2 volume :=
          memLp_indicator_const 2 measurableSet_Icc (1 : ℂ) (Or.inr (by simp))
        set w := hwl.toLp (Set.indicator (Set.Icc a b) (fun _ => (1 : ℂ)))
        have hpt_tend := ((plancherelFn_tendsto u).comp (tendsto_add_atTop_nat 1))
        have hin := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := w)) hpt_tend
        have heq_in : ∀ (z : Lp ℂ 2 (volume : Measure ℝ)),
            @inner ℂ _ _ w z = ∫ y in Set.Icc a b, (z : ℝ → ℂ) y := fun z => by
          rw [L2.inner_def, ← integral_indicator measurableSet_Icc]
          refine integral_congr_ae ?_
          filter_upwards [hwl.coeFn_toLp]
            with y hy
          rw [RCLike.inner_apply, hy]
          by_cases hm : y ∈ Set.Icc a b
          · simp [Set.indicator_of_mem hm]
          · simp [Set.indicator_of_notMem hm]
        simp_rw [Function.comp_def, heq_in] at hin
        refine hin.congr fun m => ?_
        refine setIntegral_congr_ae measurableSet_Icc ?_
        suffices hae_m : ∀ᵐ y : ℝ, ((fourierLine_l2_le (trunc_l1_and_l2 u (m + 1)).1
            (trunc_l1_and_l2 u (m + 1)).2).1.toLp _ : ℝ → ℂ) y = gm (m + 1) y from
          hae_m.mono fun y hy _ => hy
        have hfu : fourierLine (Set.indicator (Set.Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ))
            (u : ℝ → ℂ)) = gm (m + 1) := by
          ext y; unfold gm fourierLine; refine integral_congr_ae ?_
          filter_upwards [(arctanPhaseWeight_l2 one_pos n).1.coeFn_toLp] with t ht
          set J := Set.Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ)
          congr 1
          by_cases htm : t ∈ J
          · rw [Set.indicator_of_mem htm, Set.indicator_of_mem htm, ht]; rfl
          · rw [Set.indicator_of_notMem htm, Set.indicator_of_notMem htm]
        filter_upwards [(fourierLine_l2_le (trunc_l1_and_l2 u (m + 1)).1
          (trunc_l1_and_l2 u (m + 1)).2).1.coeFn_toLp] with y hy
        rw [hy, hfu]
      exact tendsto_nhds_unique hlhs hrhs
    set d : Lp ℂ 2 (volume : Measure ℝ) := v - plancherelOp u
    suffices hd : d = 0 from sub_eq_zero.mp hd
    have hstep_zero : ∀ a b : ℝ, ∫ y in Set.Ioc a b, (d : ℝ → ℂ) y = 0 := by
      intro a b
      have hdiff : ∀ p q : ℝ, p < q → (0 < p ∨ q < 0) →
          ∫ y in Set.Ioc p q, (d : ℝ → ℂ) y = 0 := fun p q hpq hsep => by
        rw [← integral_Icc_eq_integral_Ioc]
        have heq : (∫ y in Set.Icc p q, (d : ℝ → ℂ) y) =
            (∫ y in Set.Icc p q, oscillatoryFactor 1 (n : ℝ) y) -
              ∫ y in Set.Icc p q, (plancherelOp u : ℝ → ℂ) y := by
          rw [← integral_sub (unitProfile_l1_l2 n).1.integrableOn
            (((Lp.memLp (plancherelOp u)).restrict _).integrable one_le_two)]
          refine integral_congr_ae (Measure.restrict_le_self.absolutelyContinuous ?_)
          filter_upwards [Lp.coeFn_sub v (plancherelOp u), (unitProfile_l1_l2 n).2.coeFn_toLp]
            with y h1' h2'
          rw [h1', Pi.sub_apply, h2']
        rw [heq, hpair hpq hsep, sub_self]
      have hdi : IntegrableOn (d : ℝ → ℂ) (Set.Ioc a b) volume :=
        ((Lp.memLp d).restrict _).integrable one_le_two
      have hpos_z : ∀ q : ℝ, 0 < q → ∫ y in Set.Ioc 0 q, (d : ℝ → ℂ) y = 0 := fun q hq => by
        have ht : Tendsto (fun m : ℕ =>
            ∫ y in (0 : ℝ)..q, Set.indicator (Set.Ioc (q / ((m : ℝ) + 2)) q) (d : ℝ → ℂ) y)
            atTop (nhds (∫ y in (0 : ℝ)..q, (d : ℝ → ℂ) y)) := by
          refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
            (fun y => ‖(d : ℝ → ℂ) y‖)
            (Eventually.of_forall fun m =>
              ((Lp.aestronglyMeasurable d).indicator measurableSet_Ioc).restrict)
            (Eventually.of_forall fun m => Eventually.of_forall fun y _ =>
              norm_indicator_le_norm_self _ _)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.le).mpr
              (((Lp.memLp d).restrict _).integrable one_le_two).norm)
            (Eventually.of_forall fun y hy => ?_)
          rw [Set.uIoc_of_le hq.le] at hy
          obtain ⟨N, hN⟩ := exists_nat_gt (q / y)
          refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun m hm => ?_)
          have hlt : q / ((m : ℝ) + 2) < y := by
            rw [div_lt_iff₀ (by positivity)]
            have hNm : (N : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (show N ≤ m + 2 by omega)
            have := (div_lt_iff₀ hy.1).mp (hN.trans_le hNm)
            linarith
          have hmem : y ∈ Set.Ioc (q / ((m : ℝ) + 2)) q := ⟨hlt, hy.2⟩
          exact (Set.indicator_of_mem hmem (d : ℝ → ℂ)).symm
        rw [intervalIntegral.integral_of_le hq.le] at ht
        refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun m => ?_)
        symm
        have hsub' : Set.Ioc (q / ((m : ℝ) + 2)) q ⊆ Set.Ioc 0 q :=
          Set.Ioc_subset_Ioc_left (by positivity)
        rw [intervalIntegral.integral_of_le hq.le, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr hsub',
          hdiff _ q (div_lt_self hq (by linarith [Nat.cast_nonneg (α := ℝ) m]))
            (Or.inl (by positivity))]
      have hneg_z : ∀ p : ℝ, p < 0 → ∫ y in Set.Ioc p 0, (d : ℝ → ℂ) y = 0 := fun p hp => by
        have ht : Tendsto (fun m : ℕ =>
            ∫ y in p..(0 : ℝ), Set.indicator (Set.Ioc p (p / ((m : ℝ) + 2))) (d : ℝ → ℂ) y)
            atTop (nhds (∫ y in p..(0 : ℝ), (d : ℝ → ℂ) y)) := by
          refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
            (fun y => ‖(d : ℝ → ℂ) y‖)
            (Eventually.of_forall fun _ =>
              ((Lp.aestronglyMeasurable d).indicator measurableSet_Ioc).restrict)
            (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ =>
              norm_indicator_le_norm_self _ _)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr
              (((Lp.memLp d).restrict _).integrable one_le_two).norm)
            ((by rw [ae_iff]; simp : ∀ᵐ y : ℝ, y ≠ 0).mono fun y hy0 hy => ?_)
          rw [Set.uIoc_of_le hp.le] at hy
          have hyn : y < 0 := lt_of_le_of_ne hy.2 hy0
          obtain ⟨N, hN⟩ := exists_nat_gt (p / y)
          refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun m hm => ?_)
          have hlt : y < p / ((m : ℝ) + 2) := by
            have h1 : (-p) / ((m : ℝ) + 2) < -y := by
              rw [div_lt_iff₀ (by positivity)]
              have h2 : (-p) / (-y) < ((m : ℝ) + 2) := by
                rw [neg_div_neg_eq]; exact hN.trans_le (by exact_mod_cast (by omega : N ≤ m + 2))
              have := (div_lt_iff₀ (neg_pos.mpr hyn)).mp h2
              linarith
            linarith [show p / ((m : ℝ) + 2) = -((-p) / ((m : ℝ) + 2)) by ring]
          have hmem : y ∈ Set.Ioc p (p / ((m : ℝ) + 2)) := ⟨hy.1, hlt.le⟩
          exact (Set.indicator_of_mem hmem (d : ℝ → ℂ)).symm
        rw [intervalIntegral.integral_of_le hp.le] at ht
        refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun m => ?_)
        symm
        have hpm : p / ((m : ℝ) + 2) < 0 := div_neg_of_neg_of_pos hp (by positivity)
        have hpp : p < p / ((m : ℝ) + 2) := by
          rw [lt_div_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hsub' : Set.Ioc p (p / ((m : ℝ) + 2)) ⊆ Set.Ioc p 0 :=
          Set.Ioc_subset_Ioc_right hpm.le
        rw [intervalIntegral.integral_of_le hp.le, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr hsub', hdiff p _ hpp (Or.inr hpm)]
      clear hdi
      rcases le_or_gt b a with hba | hab
      · rw [Set.Ioc_eq_empty (not_lt.mpr hba), setIntegral_empty]
      · rcases lt_trichotomy 0 a with ha | rfl | ha
        · exact hdiff a b hab (Or.inl ha)
        · exact hpos_z b hab
        · rcases lt_trichotomy b 0 with hb | rfl | hb
          · exact hdiff a b hab (Or.inr hb)
          · exact hneg_z a ha
          · rw [← Set.Ioc_union_Ioc_eq_Ioc ha.le hb.le,
              setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                (((Lp.memLp d).restrict _).integrable one_le_two)
                (((Lp.memLp d).restrict _).integrable one_le_two),
              hneg_z a ha, hpos_z b hb, add_zero]
    have hd_zero_inner : ∀ w : Lp ℂ 2 (volume : Measure ℝ), @inner ℂ _ _ w d = 0 := by
      intro w
      have hind_z : ∀ s : Set ℝ, MeasurableSet s → volume s < ⊤ →
          ∫ y in s, (d : ℝ → ℂ) y = 0 := by
        intro s hs hsf
        obtain ⟨N, _⟩ := exists_nat_ge (0 : ℝ)
        have hN : ∀ M : ℕ, ∫ y in s ∩ Set.Ioc (-(M : ℝ)) (M : ℝ), (d : ℝ → ℂ) y = 0 := by
          intro M
          set JM := Set.Ioc (-(M : ℝ)) (M : ℝ)
          have hdi : IntegrableOn (d : ℝ → ℂ) JM volume :=
            ((Lp.memLp d).restrict _).integrable one_le_two
          have hreal : ∀ (f : ℝ → ℝ), IntegrableOn f JM volume →
              (∀ p q : ℝ, p ≤ q → Set.Ioc p q ⊆ JM → ∫ y in Set.Ioc p q, f y = 0) →
              ∀ E : Set ℝ, MeasurableSet E → E ⊆ JM → ∫ y in E, f y = 0 := by
            intro f hfi hpi
            have hsys : IsPiSystem {A : Set ℝ | ∃ p q, p ≤ q ∧ A = Set.Ioc p q} := by
              rintro _ ⟨p₁, q₁, _, rfl⟩ _ ⟨p₂, q₂, _, rfl⟩ hne
              rw [Set.Ioc_inter_Ioc]
              refine ⟨max p₁ p₂, min q₁ q₂, ?_, rfl⟩
              obtain ⟨x, hx⟩ := hne; rw [Set.Ioc_inter_Ioc] at hx; linarith [hx.1, hx.2]
            have hgen : (inferInstance : MeasurableSpace ℝ) =
                MeasurableSpace.generateFrom {A : Set ℝ | ∃ p q, p ≤ q ∧ A = Set.Ioc p q} := by
              refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
              · rw [Real.measurableSpace, borel_eq_generateFrom_Ioc]
                refine MeasurableSpace.generateFrom_le ?_
                rintro _ ⟨p, q, hpq, rfl⟩
                exact MeasurableSpace.measurableSet_generateFrom ⟨p, q, hpq.le, rfl⟩
              · rintro _ ⟨p, q, _, rfl⟩; exact measurableSet_Ioc
            have hall : ∀ E : Set ℝ, MeasurableSet E → ∫ y in E ∩ JM, f y = 0 := fun E hEm =>
              MeasurableSpace.induction_on_inter (C := fun E _ => ∫ y in E ∩ JM, f y = 0)
                hgen hsys (by simp)
              (fun A ⟨p, q, hpq, hA⟩ => by
                subst hA; rw [Set.Ioc_inter_Ioc]
                by_cases hle : max p (-(M : ℝ)) ≤ min q (M : ℝ)
                · exact hpi _ _ hle (Set.Ioc_subset_Ioc (le_max_right _ _) (min_le_right _ _))
                · rw [Set.Ioc_eq_empty (fun h => hle h.le), setIntegral_empty])
              (fun A hAm ih => by
                have hsplit : ∫ y in JM, f y =
                    (∫ y in A ∩ JM, f y) + ∫ y in Aᶜ ∩ JM, f y := by
                  have hun : (A ∩ JM) ∪ (Aᶜ ∩ JM) = JM := by
                    ext y; by_cases hy : y ∈ A <;> simp [hy]
                  rw [← setIntegral_union
                    (Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1.1)
                    (hAm.compl.inter measurableSet_Ioc)
                    (hfi.mono_set Set.inter_subset_right)
                    (hfi.mono_set Set.inter_subset_right), hun]
                have hJM0 := hpi (-(M : ℝ)) (M : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) M])
                  Set.Subset.rfl
                linarith)
              (fun g hgd hgm ih => by
                rw [Set.iUnion_inter, MeasureTheory.integral_iUnion
                  (fun i => (hgm i).inter measurableSet_Ioc)
                  (fun i j hij => (hgd hij).mono Set.inter_subset_left Set.inter_subset_left)
                  (hfi.mono_set (Set.iUnion_subset fun _ => Set.inter_subset_right))]
                rw [tsum_congr fun i => ih i, tsum_zero]) E hEm
            intro E hEm hEJ; simpa only [Set.inter_eq_left.mpr hEJ] using hall E hEm
          have hre := hreal (fun y => ((d : ℝ → ℂ) y).re) hdi.re
            (fun p q _ _ => by
              have hi : IntegrableOn (d : ℝ → ℂ) (Set.Ioc p q) volume :=
                ((Lp.memLp d).restrict _).integrable one_le_two
              change ∫ y in Set.Ioc p q, Complex.reCLM ((d : ℝ → ℂ) y) = 0
              rw [Complex.reCLM.integral_comp_comm hi, hstep_zero]; rfl)
            (s ∩ JM) (hs.inter measurableSet_Ioc) Set.inter_subset_right
          have him := hreal (fun y => ((d : ℝ → ℂ) y).im) hdi.im
            (fun p q _ _ => by
              have hi : IntegrableOn (d : ℝ → ℂ) (Set.Ioc p q) volume :=
                ((Lp.memLp d).restrict _).integrable one_le_two
              change ∫ y in Set.Ioc p q, Complex.imCLM ((d : ℝ → ℂ) y) = 0
              rw [Complex.imCLM.integral_comp_comm hi, hstep_zero]; rfl)
            (s ∩ JM) (hs.inter measurableSet_Ioc) Set.inter_subset_right
          have his : IntegrableOn (d : ℝ → ℂ) (s ∩ JM) volume :=
            hdi.mono_set Set.inter_subset_right
          refine Complex.ext ?_ ?_
          · change Complex.reCLM (∫ y in s ∩ JM, (d : ℝ → ℂ) y) = 0
            rwa [← Complex.reCLM.integral_comp_comm his]
          · change Complex.imCLM (∫ y in s ∩ JM, (d : ℝ → ℂ) y) = 0
            rwa [← Complex.imCLM.integral_comp_comm his]
        have hdi_s : IntegrableOn (d : ℝ → ℂ) s volume := by
          have : Fact (volume s < ⊤) := ⟨hsf⟩
          exact ((Lp.memLp d).restrict s).integrable one_le_two
        have ht : Tendsto (fun M : ℕ =>
            ∫ y in s, Set.indicator (Set.Ioc (-(M : ℝ)) (M : ℝ)) (d : ℝ → ℂ) y)
            atTop (nhds (∫ y in s, (d : ℝ → ℂ) y)) := by
          refine tendsto_integral_of_dominated_convergence (fun y => ‖(d : ℝ → ℂ) y‖)
            (fun _ => ((Lp.aestronglyMeasurable d).indicator measurableSet_Ioc).restrict)
            hdi_s.norm
            (fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _)
            (Eventually.of_forall fun y => ?_)
          obtain ⟨K, hK⟩ := exists_nat_gt |y|
          refine tendsto_const_nhds.congr' ((eventually_ge_atTop K).mono fun M hM => ?_)
          have hlt : |y| < (M : ℝ) := hK.trans_le (Nat.cast_le.mpr hM)
          have hmem : y ∈ Set.Ioc (-(M : ℝ)) (M : ℝ) :=
            ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2.le⟩
          exact (Set.indicator_of_mem hmem (d : ℝ → ℂ)).symm
        refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun M => ?_)
        symm; rw [setIntegral_indicator measurableSet_Ioc, hN M]
      have hsf_dense : Dense (Lp.simpleFunc ℂ 2 (volume : Measure ℝ) :
          Set (Lp ℂ 2 (volume : Measure ℝ))) :=
        Lp.simpleFunc.dense (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      have hsf_z : ∀ z ∈ Lp.simpleFunc ℂ 2 (volume : Measure ℝ), @inner ℂ _ _ z d = 0 := by
        have hsub : ∀ q : Lp.simpleFunc ℂ 2 (volume : Measure ℝ),
            @inner ℂ _ _ (q : Lp ℂ 2 volume) d = 0 := by
          refine Lp.simpleFunc.induction (α := ℝ) (E := ℂ) (p := 2) (μ := volume)
            (by norm_num) (by norm_num) (fun c s hs hsf => ?_)
            (fun {f g} _ _ _ hf hg => by
              rw [AddSubgroup.coe_add, inner_add_left, hf, hg, add_zero])
          rw [L2.inner_def]
          have hcoe : (((Lp.simpleFunc.indicatorConst 2 hs hsf.ne c :
              Lp.simpleFunc ℂ 2 volume) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
              s.indicator (fun _ => c) := indicatorConstLp_coeFn (hs := hs) (hμs := hsf.ne)
          have heq : (∫ y : ℝ, @inner ℂ _ _
                (((Lp.simpleFunc.indicatorConst 2 hs hsf.ne c :
                  Lp.simpleFunc ℂ 2 volume) : Lp ℂ 2 volume) y)
                ((d : ℝ → ℂ) y)) =
              star c * ∫ y in s, (d : ℝ → ℂ) y := by
            rw [← integral_const_mul, ← integral_indicator hs]
            refine integral_congr_ae (hcoe.mono fun y hy => ?_)
            dsimp only; rw [hy, RCLike.inner_apply, RCLike.star_def]
            by_cases hm : y ∈ s
            · simp [Set.indicator_of_mem hm, mul_comm]
            · simp [Set.indicator_of_notMem hm]
          rw [heq, hind_z s hs hsf, mul_zero]
        exact fun z hz => hsub ⟨z, hz⟩
      have hclosed : IsClosed {z : Lp ℂ 2 (volume : Measure ℝ) | @inner ℂ _ _ z d = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact hclosed.closure_subset_iff.mpr hsf_z (hsf_dense w)
    exact ext_inner_left ℂ fun w => (hd_zero_inner w).trans (inner_zero_right w).symm
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  have hsc_mp : ∀ {f : ℝ → ℂ}, f =ᵐ[volume] (0 : ℝ → ℂ) →
      (fun x : ℝ => f (R * x)) =ᵐ[volume] 0 := fun hf => ae_zero_comp_mul hR hf
  have h1_sc : (fun x : ℝ => (R : ℂ) * oscillatoryFactor 1 (n : ℝ) (R * x)) =ᵐ[volume]
      fun x : ℝ => (R : ℂ) * (plancherelOp ((arctanPhaseWeight_l2 one_pos n).1.toLp
        (arctanPhaseWeight 1 n)) : ℝ → ℂ) (R * x) := by
    have hd := hsc_mp (f := fun y => oscillatoryFactor 1 (n : ℝ) y -
      (plancherelOp ((arctanPhaseWeight_l2 one_pos n).1.toLp
        (arctanPhaseWeight 1 n)) : ℝ → ℂ) y)
      (h1.mono fun y hy => sub_eq_zero.mpr hy)
    exact hd.mono fun x hx => by dsimp only at hx ⊢; rw [sub_eq_zero.mp hx]
  have hpl_sc : (fun x : ℝ => (R : ℂ) * (plancherelOp ((arctanPhaseWeight_l2 one_pos n).1.toLp
        (arctanPhaseWeight 1 n)) : ℝ → ℂ) (R * x)) =ᵐ[volume]
      (plancherelOp ((arctanPhaseWeight_l2 hR n).1.toLp (arctanPhaseWeight R n)) : ℝ → ℂ) := by
    set u₁ := (arctanPhaseWeight_l2 one_pos n).1.toLp (arctanPhaseWeight 1 n)
    set uR := (arctanPhaseWeight_l2 hR n).1.toLp (arctanPhaseWeight R n)
    have hsm : ∀ {g : ℝ → ℂ} (hg : MemLp g 2 volume),
        MemLp (fun x : ℝ => (R : ℂ) * g (R * x)) 2 volume := fun {g} hg => by
      have hm : AEStronglyMeasurable (fun x : ℝ => g (R * x)) volume :=
        ⟨fun x => hg.1.mk g (R * x),
          hg.1.stronglyMeasurable_mk.comp_measurable (measurable_const_mul R),
          (hsc_mp (hg.1.ae_eq_mk.mono fun y hy => sub_eq_zero.mpr hy)).mono
            fun x hx => sub_eq_zero.mp hx⟩
      have hsq : Integrable (fun x : ℝ => ‖g (R * x)‖ ^ 2) volume :=
        (hg.integrable_norm_pow (by norm_num)).comp_mul_left' hR.ne'
      exact ((memLp_two_iff_integrable_sq_norm hm).mpr hsq).const_mul (R : ℂ)
    have hseq : Tendsto (fun m : ℕ =>
        (hsm (Lp.memLp ((fourierLine_l2_le (trunc_l1_and_l2 u₁ m).1
          (trunc_l1_and_l2 u₁ m).2).1.toLp _))).toLp _) atTop
        (nhds ((hsm (Lp.memLp (plancherelOp u₁))).toLp _)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : ∀ (z : Lp ℂ 2 (volume : Measure ℝ)),
          ‖(hsm (Lp.memLp z)).toLp (fun x => (R : ℂ) * (z : ℝ → ℂ) (R * x))‖ =
            Real.sqrt R * ‖z‖ := fun z => by
        rw [← Real.sqrt_sq (norm_nonneg _), ← integral_norm_sq_eq_lp_norm_sq]
        have heq : (∫ x : ℝ, ‖(((hsm (Lp.memLp z)).toLp _ : Lp ℂ 2 volume) : ℝ → ℂ) x‖ ^ 2) =
            R ^ 2 * ∫ x : ℝ, ‖(z : ℝ → ℂ) (R * x)‖ ^ 2 := by
          rw [← integral_const_mul]
          refine integral_congr_ae ((hsm (Lp.memLp z)).coeFn_toLp.mono fun x hx => ?_)
          dsimp only; rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow]
        rw [heq, Measure.integral_comp_mul_left (fun y => ‖(z : ℝ → ℂ) y‖ ^ 2) R,
          abs_inv, abs_of_pos hR, smul_eq_mul, integral_norm_sq_eq_lp_norm_sq,
          show R ^ 2 * (R⁻¹ * ‖z‖ ^ 2) = R * ‖z‖ ^ 2 by field_simp [hR.ne'],
          Real.sqrt_mul hR.le, Real.sqrt_sq (norm_nonneg _)]
      have hsub_eq : ∀ m : ℕ,
          ‖(hsm (Lp.memLp ((fourierLine_l2_le (trunc_l1_and_l2 u₁ m).1
              (trunc_l1_and_l2 u₁ m).2).1.toLp _))).toLp _ -
            (hsm (Lp.memLp (plancherelOp u₁))).toLp _‖ =
          Real.sqrt R * ‖(fourierLine_l2_le (trunc_l1_and_l2 u₁ m).1
              (trunc_l1_and_l2 u₁ m).2).1.toLp _ - plancherelOp u₁‖ := fun m => by
        set zm := (fourierLine_l2_le (trunc_l1_and_l2 u₁ m).1 (trunc_l1_and_l2 u₁ m).2).1.toLp _
        rw [← hnorm (zm - plancherelOp u₁)]; congr 1; rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_sub ((hsm (Lp.memLp zm)).toLp _)
            ((hsm (Lp.memLp (plancherelOp u₁))).toLp _),
          (hsm (Lp.memLp zm)).coeFn_toLp, (hsm (Lp.memLp (plancherelOp u₁))).coeFn_toLp,
          (hsm (Lp.memLp (zm - plancherelOp u₁))).coeFn_toLp,
          hsc_mp ((Lp.coeFn_sub zm (plancherelOp u₁)).mono fun y hy => sub_eq_zero.mpr hy)]
          with x h1' h2' h3' h4' h5'
        rw [h1', Pi.sub_apply, h2', h3', h4', sub_eq_zero.mp h5', Pi.sub_apply, mul_sub]
      simp_rw [hsub_eq]
      have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp (plancherelFn_tendsto u₁)).const_mul
        (Real.sqrt R)
      rwa [mul_zero] at h0
    have hseq2 : Tendsto (fun m : ℕ =>
        (hsm (Lp.memLp ((fourierLine_l2_le (trunc_l1_and_l2 u₁ m).1
          (trunc_l1_and_l2 u₁ m).2).1.toLp _))).toLp _) atTop
        (nhds (plancherelOp uR)) := by
      set fm : ℕ → ℝ → ℂ := fun m k =>
        Set.indicator (Set.Icc (-((m : ℝ) * R)) ((m : ℝ) * R)) (arctanPhaseWeight R n) k
      have hfm1 : ∀ m, Integrable (fm m) volume := fun m =>
        (integrable_indicator_iff measurableSet_Icc).mpr
          (((arctanPhaseWeight_l2 hR n).1.restrict _).integrable one_le_two)
      have hfm2 : ∀ m, MemLp (fm m) 2 volume := fun m =>
        (arctanPhaseWeight_l2 hR n).1.indicator measurableSet_Icc
      have hfm_eq : ∀ m, (hsm (Lp.memLp ((fourierLine_l2_le (trunc_l1_and_l2 u₁ m).1
            (trunc_l1_and_l2 u₁ m).2).1.toLp _))).toLp _ =
          plancherelOp ((hfm2 m).toLp (fm m)) := fun m => by
        rw [Lp.ext_iff]
        filter_upwards [(hsm (Lp.memLp ((fourierLine_l2_le (trunc_l1_and_l2 u₁ m).1
              (trunc_l1_and_l2 u₁ m).2).1.toLp _))).coeFn_toLp,
          hsc_mp (((fourierLine_l2_le (trunc_l1_and_l2 u₁ m).1
              (trunc_l1_and_l2 u₁ m).2).1.coeFn_toLp).mono fun y hy => sub_eq_zero.mpr hy),
          plancherelOp_coeFn_of_l1 (hfm1 m) (hfm2 m)] with x h1' h2' h3'
        rw [h1', sub_eq_zero.mp h2', h3']
        unfold fourierLine fm
        have hsub := Measure.integral_comp_mul_right
          (fun k : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) *
            Set.indicator (Set.Icc (-((m : ℝ) * R)) ((m : ℝ) * R)) (arctanPhaseWeight R n) k) R
        rw [abs_inv, abs_of_pos hR, Complex.real_smul, Complex.ofReal_inv] at hsub
        have hsub' : (∫ k : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) *
            Set.indicator (Set.Icc (-((m : ℝ) * R)) ((m : ℝ) * R)) (arctanPhaseWeight R n) k) =
            (R : ℂ) * ∫ t : ℝ, Complex.exp (-Complex.I * (x : ℂ) * ((t * R : ℝ) : ℂ)) *
              Set.indicator (Set.Icc (-((m : ℝ) * R)) ((m : ℝ) * R))
                (arctanPhaseWeight R n) (t * R) := by
          rw [hsub, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_mul]
        have hfl : (∫ k : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
            Set.indicator (Set.Icc (-((m : ℝ) * R)) ((m : ℝ) * R))
              (arctanPhaseWeight R n) k) =
          (∫ k : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) *
            Set.indicator (Set.Icc (-((m : ℝ) * R)) ((m : ℝ) * R))
              (arctanPhaseWeight R n) k) :=
          integral_congr_ae (Eventually.of_forall fun k => by dsimp only; ring)
        symm; refine hfl.trans (hsub'.trans (congr_arg ((R : ℂ) * ·) (integral_congr_ae ?_)))
        filter_upwards [(arctanPhaseWeight_l2 one_pos n).1.coeFn_toLp] with t ht
        have hiff : t * R ∈ Set.Icc (-((m : ℝ) * R)) ((m : ℝ) * R) ↔
            t ∈ Set.Icc (-(m : ℝ)) (m : ℝ) := by
          simp only [Set.mem_Icc, ← neg_mul, mul_le_mul_iff_left₀ hR]
        by_cases htm : t ∈ Set.Icc (-(m : ℝ)) (m : ℝ)
        · rw [Set.indicator_of_mem htm, Set.indicator_of_mem (hiff.mpr htm), ht]
          unfold arctanPhaseWeight
          rw [mul_div_cancel_right₀ _ hR.ne', div_one, one_pow, div_one,
            show (t * R) ^ 2 / R ^ 2 = t ^ 2 by field_simp [hR.ne']]
          congr 1; congr 1; push_cast; ring_nf
        · rw [Set.indicator_of_notMem htm, Set.indicator_of_notMem (mt hiff.mp htm),
            mul_zero, mul_zero]
      simp_rw [hfm_eq]
      refine plancherelOp.continuous.continuousAt.tendsto.comp ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun m : ℕ => ∫ k : ℝ, ‖fm m k - arctanPhaseWeight R n k‖ ^ 2)
          atTop (nhds 0) := by
        rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
        refine tendsto_integral_of_dominated_convergence
          (fun k => ‖arctanPhaseWeight R n k‖ ^ 2)
          (fun m => (((hfm2 m).sub (arctanPhaseWeight_l2 hR n).1).1.norm.pow 2))
          ((arctanPhaseWeight_l2 hR n).1.integrable_norm_pow (by norm_num))
          (fun m => Eventually.of_forall fun k => by
            dsimp only [fm]; rw [Real.norm_of_nonneg (sq_nonneg _)]
            by_cases hk : k ∈ Set.Icc (-((m : ℝ) * R)) ((m : ℝ) * R) <;>
              simp [Set.indicator_of_mem, Set.indicator_of_notMem, hk])
          (Eventually.of_forall fun k => by
            obtain ⟨K, hK⟩ := exists_nat_ge (|k| / R)
            refine tendsto_const_nhds.congr' ((eventually_ge_atTop K).mono fun m hm => ?_)
            have hk : |k| ≤ (m : ℝ) * R :=
              (div_le_iff₀ hR).mp (hK.trans (Nat.cast_le.mpr hm))
            dsimp only [fm]
            rw [Set.indicator_of_mem (s := Set.Icc (-((m : ℝ) * R)) ((m : ℝ) * R))
                (abs_le.mp hk),
              sub_self, norm_zero, zero_pow two_ne_zero])
      have heq_n : ∀ m, ‖(hfm2 m).toLp (fm m) - uR‖ =
          Real.sqrt (∫ k : ℝ, ‖fm m k - arctanPhaseWeight R n k‖ ^ 2) := fun m => by
        rw [← Real.sqrt_sq (norm_nonneg _), ← integral_norm_sq_eq_lp_norm_sq]; congr 1
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hfm2 m).toLp (fm m)) uR, (hfm2 m).coeFn_toLp,
          (arctanPhaseWeight_l2 hR n).1.coeFn_toLp] with k h1' h2' h3'
        rw [h1', Pi.sub_apply, h2', h3']
      simp_rw [heq_n]; rw [show (0 : ℝ) = Real.sqrt 0 by simp]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have hid := tendsto_nhds_unique hseq hseq2
    filter_upwards [((hsm (Lp.memLp (plancherelOp u₁))).coeFn_toLp).symm] with x hx
    rw [hx, hid]
  filter_upwards [hne0, h1_sc, hpl_sc] with x hx h1x h2x
  rw [(oscillatoryFactor_lattice_tendsto hR n hx).2, h1x, h2x]

private theorem cayleyArctanSeq_eq_fourier {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) (n : ℤ) :
    Integrable (fun x : ℝ => oscillatoryFactor R ((n : ℝ) / R) x * f x) volume ∧
      cayleyArctanSeq R f n =
        fourierCayleySeq R (plancherelOp (hf.toLp f) : ℝ → ℂ) n := by
  set w := (arctanPhaseWeight_l2 hR n).1.toLp (arctanPhaseWeight R n)
  have hae := oscillatoryFactor_eq_plancherel_ae hR n
  have hosc_l2 : MemLp (oscillatoryFactor R ((n : ℝ) / R)) 2 volume :=
    (Lp.memLp (plancherelOp w)).ae_eq hae.symm
  have hreal_ae : ∀ᵐ x : ℝ, star (oscillatoryFactor R ((n : ℝ) / R) x) =
      oscillatoryFactor R ((n : ℝ) / R) x := by
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ x : ℝ, x ≠ 0)] with x hx
    rw [(oscillatoryFactor_lattice_tendsto hR n hx).2, RCLike.star_def, map_mul,
      Complex.conj_ofReal]
    congr 1; rw [Complex.conj_eq_iff_im]
    exact (unitProfile_real_and_reflect n (mul_ne_zero hR.ne' hx)).1
  have hint : Integrable (fun x : ℝ => oscillatoryFactor R ((n : ℝ) / R) x * f x) volume :=
    (hosc_l2.integrable_mul hf).congr (Eventually.of_forall fun _ => rfl)
  refine ⟨hint, ?_⟩
  have h1 : cayleyArctanSeq R f n = @inner ℂ _ _ (plancherelOp w) (hf.toLp f) := by
    unfold cayleyArctanSeq; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae, hreal_ae, hf.coeFn_toLp] with x hx1 hx2 hx3
    rw [← hx1, hx3, RCLike.inner_apply, ← RCLike.star_def, hx2, mul_comm]
  have hconj_w : ∀ k : ℝ, star (arctanPhaseWeight R n (-k)) = arctanPhaseWeight R n k := by
    intro k; unfold arctanPhaseWeight
    simp only [RCLike.star_def, map_mul, ← Complex.exp_conj, map_inv₀, Complex.conj_ofReal,
      Complex.conj_I, neg_div, Real.arctan_neg, even_two.neg_pow]
    congr 1; congr 1; push_cast; ring_nf
  rw [h1, plancherelOp_adjoint]
  have href : invPlancherelOp (hf.toLp f) = reflectLp (plancherelOp (hf.toLp f)) := rfl
  rw [href, L2.inner_def]
  have h2 : (∫ k : ℝ, @inner ℂ _ _ ((w : ℝ → ℂ) k)
        ((reflectLp (plancherelOp (hf.toLp f)) : ℝ → ℂ) k)) =
      ∫ k : ℝ, star (arctanPhaseWeight R n k) *
        (plancherelOp (hf.toLp f) : ℝ → ℂ) (-k) := by
    refine integral_congr_ae ?_
    filter_upwards [(arctanPhaseWeight_l2 hR n).1.coeFn_toLp,
      reflectLp_coeFn (plancherelOp (hf.toLp f))] with k hk1 hk2
    rw [hk1, hk2, RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  rw [h2, ← integral_neg_eq_self]
  unfold fourierCayleySeq
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only; rw [neg_neg, hconj_w k, mul_comm]

private theorem cayleyArctan_isometry_and_parity {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    Summable (fun n : ℤ => ‖cayleyArctanSeq R f n‖ ^ 2) ∧
      (1 / R) * (∑' n : ℤ, ‖cayleyArctanSeq R f n‖ ^ 2) =
        (2 * Real.pi) ^ 2 * (eLpNorm f 2 volume).toReal ^ 2 ∧
      (1 / R) * (∑' m : ℤ, ‖cayleyArctanSeq R f (2 * m + 1)‖ ^ 2) =
        2 * Real.pi ^ 2 * (eLpNorm f 2 volume).toReal ^ 2 ∧
      (1 / R) * (∑' m : ℤ, ‖cayleyArctanSeq R f (2 * m)‖ ^ 2) =
        2 * Real.pi ^ 2 * (eLpNorm f 2 volume).toReal ^ 2 := by
  have heq : ∀ n : ℤ, cayleyArctanSeq R f n =
      fourierCayleySeq R (plancherelOp (hf.toLp f) : ℝ → ℂ) n :=
    fun n => (cayleyArctanSeq_eq_fourier hR hf n).2
  simp_rw [heq]
  obtain ⟨h1, h2, h3⟩ := fourierCayley_isometry_and_parity hR (Lp.memLp (plancherelOp (hf.toLp f)))
  have hpl : ∫ k : ℝ, ‖(plancherelOp (hf.toLp f) : ℝ → ℂ) k‖ ^ 2 =
      2 * Real.pi * (eLpNorm f 2 volume).toReal ^ 2 := by
    rw [integral_norm_sq_eq_lp_norm_sq, plancherelOp_norm_sq, Lp.norm_toLp]
  rw [hpl] at h1 h2 h3
  refine ⟨h1.summable, ?_, ?_, ?_⟩
  · rw [h1.tsum_eq]; field_simp [hR.ne']
  · rw [h2.tsum_eq]; field_simp [hR.ne']
  · rw [h3.tsum_eq]; field_simp [hR.ne']

private theorem commutator_repr_and_bound {G : ℝ → ℂ} {M : ℝ}
    (hGm : AEStronglyMeasurable G volume) (hGb : ∀ x : ℝ, ‖G x‖ ≤ M)
    {R : ℝ} (hR : 0 < R) :
    0 ≤ M ∧
      (∀ f : ℝ → ℂ, MemLp f 2 volume → ∀ n : ℤ,
        Integrable (fun x : ℝ => integralKernel G R ((n : ℝ) / R) x * f x) volume ∧
        ∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x =
          cayleyArctanSeq R (fun x => G x * f x) n -
            G ((n : ℝ) / R) * cayleyArctanSeq R f n) ∧
      HasOperatorNormBound G R (4 * Real.pi * M) := by
  have hM0 : 0 ≤ M := (norm_nonneg (G 0)).trans (hGb 0)
  have hGf_lp : ∀ {f : ℝ → ℂ}, MemLp f 2 volume → MemLp (fun x => G x * f x) 2 volume :=
    fun {f} hf => MemLp.mono' (hf.norm.const_mul M) (hGm.mul hf.1)
      (Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hGb x) (norm_nonneg _))
  have hrepr : ∀ f : ℝ → ℂ, MemLp f 2 volume → ∀ n : ℤ,
      Integrable (fun x : ℝ => integralKernel G R ((n : ℝ) / R) x * f x) volume ∧
      ∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x =
        cayleyArctanSeq R (fun x => G x * f x) n -
          G ((n : ℝ) / R) * cayleyArctanSeq R f n := by
    intro f hf n
    have hi1 := (cayleyArctanSeq_eq_fourier hR (hGf_lp hf) n).1
    have hi2 := ((cayleyArctanSeq_eq_fourier hR hf n).1).const_mul (G ((n : ℝ) / R))
    have heq : (fun x : ℝ => integralKernel G R ((n : ℝ) / R) x * f x) =
        fun x : ℝ => oscillatoryFactor R ((n : ℝ) / R) x * (G x * f x) -
          G ((n : ℝ) / R) * (oscillatoryFactor R ((n : ℝ) / R) x * f x) := by
      ext x; unfold integralKernel; ring
    refine ⟨heq ▸ hi1.sub hi2, ?_⟩
    rw [heq, integral_sub hi1 hi2, integral_const_mul]; rfl
  refine ⟨hM0, hrepr, by positivity, fun f hf => ?_⟩
  have h1 := cayleyArctan_isometry_and_parity hR (hGf_lp hf)
  have h2 := cayleyArctan_isometry_and_parity hR hf
  have hsum : Summable (fun n : ℤ =>
      ‖∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((h1.1.mul_left 2).add (h2.1.mul_left (2 * M ^ 2)))
    rw [(hrepr f hf n).2]
    have htr : ‖cayleyArctanSeq R (fun x => G x * f x) n -
        G ((n : ℝ) / R) * cayleyArctanSeq R f n‖ ≤
        ‖cayleyArctanSeq R (fun x => G x * f x) n‖ + M * ‖cayleyArctanSeq R f n‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hGb _) (norm_nonneg _)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith [sq_nonneg (‖cayleyArctanSeq R (fun x => G x * f x) n‖ -
      M * ‖cayleyArctanSeq R f n‖)]
  refine ⟨hsum, ?_⟩
  have hGf_nrm : (eLpNorm (fun x => G x * f x) 2 volume).toReal ^ 2 ≤
      M ^ 2 * (eLpNorm f 2 volume).toReal ^ 2 := by
    rw [memLp_two_toReal_sq (hGf_lp hf), memLp_two_toReal_sq hf, ← integral_const_mul]
    refine integral_mono ((hGf_lp hf).integrable_norm_pow (by norm_num))
      ((hf.integrable_norm_pow (by norm_num)).const_mul _) fun x => ?_
    dsimp only; rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hGb x) 2) (sq_nonneg _)
  have hle_sum : (1 / R) * (∑' n : ℤ,
      ‖∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x‖ ^ 2) ≤
      2 * ((1 / R) * ∑' n : ℤ, ‖cayleyArctanSeq R (fun x => G x * f x) n‖ ^ 2) +
        2 * M ^ 2 * ((1 / R) * ∑' n : ℤ, ‖cayleyArctanSeq R f n‖ ^ 2) := by
    have hts : (∑' n : ℤ, ‖∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x‖ ^ 2) ≤
        ∑' n : ℤ, (2 * ‖cayleyArctanSeq R (fun x => G x * f x) n‖ ^ 2 +
          2 * M ^ 2 * ‖cayleyArctanSeq R f n‖ ^ 2) :=
      hsum.tsum_le_tsum (fun n => by
        rw [(hrepr f hf n).2]
        have htr : ‖cayleyArctanSeq R (fun x => G x * f x) n -
            G ((n : ℝ) / R) * cayleyArctanSeq R f n‖ ≤
            ‖cayleyArctanSeq R (fun x => G x * f x) n‖ + M * ‖cayleyArctanSeq R f n‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hGb _) (norm_nonneg _)))
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htr 2,
          sq_nonneg (‖cayleyArctanSeq R (fun x => G x * f x) n‖ -
            M * ‖cayleyArctanSeq R f n‖)])
        ((h1.1.mul_left 2).add (h2.1.mul_left (2 * M ^ 2)))
    rw [(h1.1.mul_left 2).tsum_add (h2.1.mul_left (2 * M ^ 2)),
      tsum_mul_left, tsum_mul_left] at hts
    have := mul_le_mul_of_nonneg_left hts (show (0 : ℝ) ≤ 1 / R by positivity)
    linarith
  rw [h1.2.1, h2.2.1] at hle_sum
  have hpi2 : 0 ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hGf_nrm hpi2]

private theorem oscillatoryFactor_convergence_and_commutator {R : ℝ} (hR : 0 < R) (n : ℤ) :
    (∀ x : ℝ, x ≠ 0 →
      Tendsto (fun M : ℝ =>
        ∫ k in (-M)..M,
          Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ) +
            Complex.I * ((((n : ℝ) / R) * R * Real.arctan (k / R) : ℝ) : ℂ)) *
          ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)⁻¹)
        atTop (nhds (oscillatoryFactor R ((n : ℝ) / R) x)) ∧
      oscillatoryFactor R ((n : ℝ) / R) x =
        (R : ℂ) * oscillatoryFactor 1 (n : ℝ) (R * x) ∧
      (oscillatoryFactor R ((n : ℝ) / R) x).im = 0 ∧
      oscillatoryFactor R (((-n : ℤ) : ℝ) / R) x =
        oscillatoryFactor R ((n : ℝ) / R) (-x)) ∧
    Integrable (oscillatoryFactor R ((n : ℝ) / R)) volume ∧
    MemLp (oscillatoryFactor R ((n : ℝ) / R)) 2 volume ∧
    ∫ x : ℝ, ‖oscillatoryFactor R ((n : ℝ) / R) x‖ ^ 2 = 2 * Real.pi ^ 2 * R ∧
    (∀ f : ℝ → ℂ, Integrable f volume → MemLp f 2 volume →
      cayleyArctanSeq R f n =
        ∫ k : ℝ, fourierLine f k *
          Complex.exp (Complex.I * (n : ℂ) * (Real.arctan (k / R) : ℂ)) *
          ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)⁻¹) ∧
    (∀ G : ℝ → ℂ, ∀ M : ℝ, AEStronglyMeasurable G volume → (∀ x : ℝ, ‖G x‖ ≤ M) →
      HasOperatorNormBound G R (4 * Real.pi * M) ∧ operatorNorm G R ≤ 4 * Real.pi * M) := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, fun f hf1 hf2 => ?_, fun G M hGm hGb => ?_⟩
  · obtain ⟨ht, hsc⟩ := oscillatoryFactor_lattice_tendsto hR n hx
    obtain ⟨him, href⟩ := unitProfile_real_and_reflect n (mul_ne_zero hR.ne' hx)
    refine ⟨hsc ▸ ht, hsc, ?_, ?_⟩
    · rw [hsc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero,
        zero_mul, add_zero]
    · rw [(oscillatoryFactor_lattice_tendsto hR (-n) hx).2,
        (oscillatoryFactor_lattice_tendsto hR n (neg_ne_zero.mpr hx)).2, href, mul_neg]
  · have h1 : Integrable (fun x : ℝ => (R : ℂ) * oscillatoryFactor 1 (n : ℝ) (R * x)) volume :=
      ((unitProfile_l1_l2 n).1.comp_mul_left' hR.ne').const_mul (R : ℂ)
    exact h1.congr (((by rw [ae_iff]; simp : ∀ᵐ x : ℝ, x ≠ 0)).mono fun x hx =>
      ((oscillatoryFactor_lattice_tendsto hR n hx).2).symm)
  · exact (Lp.memLp (plancherelOp ((arctanPhaseWeight_l2 hR n).1.toLp _))).ae_eq
      (oscillatoryFactor_eq_plancherel_ae hR n).symm
  · have hae := oscillatoryFactor_eq_plancherel_ae hR n
    have heq1 : (∫ x : ℝ, ‖oscillatoryFactor R ((n : ℝ) / R) x‖ ^ 2) =
        ∫ x : ℝ, ‖(plancherelOp ((arctanPhaseWeight_l2 hR n).1.toLp
          (arctanPhaseWeight R n)) : ℝ → ℂ) x‖ ^ 2 :=
      integral_congr_ae (hae.mono fun x hx => by simp only [hx])
    rw [heq1, integral_norm_sq_eq_lp_norm_sq, plancherelOp_norm_sq,
      ← integral_norm_sq_eq_lp_norm_sq]
    have hw : (∫ k : ℝ, ‖(((arctanPhaseWeight_l2 hR n).1.toLp
          (arctanPhaseWeight R n) : Lp ℂ 2 volume) : ℝ → ℂ) k‖ ^ 2) =
        R * Real.pi := by
      refine (integral_congr_ae ((arctanPhaseWeight_l2 hR n).1.coeFn_toLp.mono fun k hk => by
        simp only [hk])).trans (arctanPhaseWeight_l2 hR n).2
    rw [hw]; ring
  · rw [(cayleyArctanSeq_eq_fourier hR hf2 n).2]; unfold fourierCayleySeq arctanPhaseWeight
    refine integral_congr_ae ((plancherelOp_coeFn_of_l1 hf1 hf2).mono fun k hk => ?_)
    dsimp only; rw [hk]; push_cast; ring
  · have hb := (commutator_repr_and_bound hGm hGb hR).2.2
    exact ⟨hb, csInf_le ⟨0, fun _ hB => hB.1⟩ hb⟩

end

private def HasCutoffOperatorNormBound (G : ℝ → ℂ) (R Λ B : ℝ) : Prop :=
  0 ≤ B ∧
    ∀ h : ℝ → ℂ, MeasureTheory.MemLp h 2 MeasureTheory.volume →
      (∀ k : ℝ, Λ < |k| → h k = 0) →
      let f : ℝ → ℂ := fun x : ℝ =>
        (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
          ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * h k
      Summable (fun n : ℤ =>
        ‖∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x‖ ^ 2) ∧
      (1 / R) *
        (∑' n : ℤ,
          ‖∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x‖ ^ 2) ≤
        B ^ 2 * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal ^ 2

private noncomputable def cutoffOperatorNorm (G : ℝ → ℂ) (R Λ : ℝ) : ℝ :=
  sInf {B : ℝ | HasCutoffOperatorNormBound G R Λ B}

section

open Filter MeasureTheory Complex Real
open scoped Topology ENNReal

private theorem bandlimited_inv_props {Λ : ℝ} (hΛ : 0 ≤ Λ) {h : ℝ → ℂ}
    (hh : MemLp h 2 volume) (hsupp : ∀ k : ℝ, Λ < |k| → h k = 0) :
    let f : ℝ → ℂ := fun x : ℝ =>
      (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
        ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * h k
    Integrable h volume ∧
      MemLp f 2 volume ∧
      (eLpNorm f 2 volume).toReal ^ 2 = (2 * Real.pi)⁻¹ * ∫ k : ℝ, ‖h k‖ ^ 2 ∧
      (∀ {R : ℝ}, 0 < R → ∀ n : ℤ, cayleyArctanSeq R f n = fourierCayleySeq R h n) := by
  intro f
  have h1 : Integrable h volume := by
    have heq : h = Set.indicator (Set.Icc (-Λ) Λ) h := by
      ext k; by_cases hk : k ∈ Set.Icc (-Λ) Λ
      · rw [Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk]; apply hsupp
        rw [Set.mem_Icc, not_and_or] at hk
        rcases hk with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    have : Fact (volume (Set.Icc (-Λ) Λ) < ⊤) := ⟨by simp⟩
    exact (hh.restrict _).integrable one_le_two
  have hfeq : f = fun x => (((2 * Real.pi : ℝ) : ℂ))⁻¹ * invFourierLine h x := by
    ext x; dsimp only [f, invFourierLine]
    congr 2; ext k; ring
  have hflp : MemLp f 2 volume := by
    have hae : ((((2 * Real.pi : ℝ) : ℂ))⁻¹ •
        invPlancherelOp (hh.toLp h) : Lp ℂ 2 volume) =ᵐ[volume]
        f := by
      filter_upwards [Lp.coeFn_smul (((2 * Real.pi : ℝ) : ℂ))⁻¹ (invPlancherelOp (hh.toLp h)),
        invPlancherelOp_coeFn_of_l1 h1 hh] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, hfeq]
    exact (Lp.memLp _).ae_eq hae
  have hpl : plancherelOp (hflp.toLp f) = hh.toLp h := by
    have hto : hflp.toLp f = (((2 * Real.pi : ℝ) : ℂ))⁻¹ • invPlancherelOp (hh.toLp h) := by
      rw [Lp.ext_iff]
      filter_upwards [hflp.coeFn_toLp,
        Lp.coeFn_smul (((2 * Real.pi : ℝ) : ℂ))⁻¹ (invPlancherelOp (hh.toLp h)),
        invPlancherelOp_coeFn_of_l1 h1 hh] with x h0 hx1 hx2
      rw [h0, hx1, Pi.smul_apply, hx2, smul_eq_mul, hfeq]
    rw [hto, map_smul, plancherelOp_comp_invPlancherelOp, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_smul]
  have hnorm : (eLpNorm f 2 volume).toReal ^ 2 = (2 * Real.pi)⁻¹ * ∫ k : ℝ, ‖h k‖ ^ 2 := by
    have hp := plancherelOp_norm_sq (hflp.toLp f)
    rw [hpl, Lp.norm_toLp, Lp.norm_toLp, memLp_two_toReal_sq hh] at hp
    field_simp [Real.pi_pos.ne']; linarith
  refine ⟨h1, hflp, hnorm, fun {R} hR n => ?_⟩
  rw [(cayleyArctanSeq_eq_fourier hR hflp n).2, hpl]
  unfold fourierCayleySeq
  exact integral_congr_ae (hh.coeFn_toLp.mono fun k hk => by dsimp only; rw [hk])

private theorem cutoffOperatorNorm_le_operatorNorm {G : ℝ → ℂ} {M R Λ : ℝ}
    (hGm : AEStronglyMeasurable G volume) (hGb : ∀ x : ℝ, ‖G x‖ ≤ M)
    (hR : 0 < R) (hΛ : 0 ≤ Λ) :
    0 ≤ cutoffOperatorNorm G R Λ ∧
      cutoffOperatorNorm G R Λ ≤ operatorNorm G R ∧
      operatorNorm G R ≤ 4 * Real.pi * M := by
  have h4 := (oscillatoryFactor_convergence_and_commutator hR 0).2.2.2.2.2 G M hGm hGb
  have himp : ∀ B : ℝ, HasOperatorNormBound G R B → HasCutoffOperatorNormBound G R Λ B :=
    fun B ⟨hB0, hB⟩ => ⟨hB0, fun h hh hs => hB _ (bandlimited_inv_props hΛ hh hs).2.1⟩
  refine ⟨le_csInf ⟨4 * Real.pi * M, himp _ h4.1⟩ fun _ hB => hB.1,
    csInf_le_csInf ⟨0, fun _ hB => hB.1⟩ ⟨4 * Real.pi * M, h4.1⟩ fun _ => himp _, h4.2⟩

private def qBump (u : ℝ) : ℝ := (max 0 (1 - u ^ 2)) ^ 2

private def qBumpD (u : ℝ) : ℝ := -4 * u * max 0 (1 - u ^ 2)

private theorem qBump_props :
    Continuous qBump ∧ Continuous qBumpD ∧
    (∀ u : ℝ, HasDerivAt qBump (qBumpD u) u) ∧
    (∀ u : ℝ, 1 ≤ |u| → qBump u = 0 ∧ qBumpD u = 0) ∧
    (∀ u : ℝ, |qBump u| ≤ 1 ∧ |qBumpD u| ≤ 4) ∧
    ∫ u : ℝ, qBump u ^ 2 = 256 / 315 := by
  have hvan : ∀ u : ℝ, 1 ≤ |u| → qBump u = 0 ∧ qBumpD u = 0 := fun u hu => by
    have h0 : max (0 : ℝ) (1 - u ^ 2) = 0 :=
      max_eq_left (by nlinarith [sq_abs u, abs_nonneg u])
    simp [qBump, qBumpD, h0]
  have hin : ∀ u : ℝ, |u| < 1 →
      qBump u = (1 - u ^ 2) ^ 2 ∧ qBumpD u = -4 * u * (1 - u ^ 2) := fun u hu => by
    have h1 : max (0 : ℝ) (1 - u ^ 2) = 1 - u ^ 2 :=
      max_eq_right (by nlinarith [sq_abs u, abs_nonneg u])
    simp [qBump, qBumpD, h1]
  refine ⟨by unfold qBump; fun_prop, by unfold qBumpD; fun_prop,
    fun u => ?_, hvan, fun u => ?_, ?_⟩
  · rcases lt_trichotomy |u| 1 with hlt | heq | hgt
    · have hd : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2) (qBumpD u) u :=
        (((hasDerivAt_pow 2 u).const_sub 1).pow 2).congr_deriv (by rw [(hin u hlt).2]; ring)
      exact hd.congr_of_eventuallyEq
        (((continuous_abs.tendsto u).eventually (gt_mem_nhds hlt)).mono fun t ht => (hin t ht).1)
    · rw [(hvan u heq.ge).2, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm'
        (eventually_nhdsWithin_of_eventually_nhds
          (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) one_pos) fun t ht => ?_))
        ((show Tendsto (fun x : ℝ => 9 * |x|) (nhds 0) (nhds 0) by
          simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul (9 : ℝ)).mono_left
          nhdsWithin_le_nhds)
      change ‖t⁻¹ • (qBump (u + t) - qBump u)‖ ≤ 9 * |t|
      rw [smul_eq_mul, (hvan u heq.ge).1, sub_zero, norm_mul, norm_inv, Real.norm_eq_abs,
        Real.norm_eq_abs]
      by_cases h1 : 1 ≤ |u + t|
      · rw [(hvan _ h1).1, abs_zero, mul_zero]; positivity
      · rw [(hin _ (lt_of_not_ge h1)).1,
          abs_of_nonneg (a := (1 - (u + t) ^ 2) ^ 2) (sq_nonneg _)]
        have hut : |1 - (u + t) ^ 2| ≤ 3 * |t| := by
          have hu2 : u ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
          rw [show 1 - (u + t) ^ 2 = -t * (2 * u + t) by linear_combination -hu2, abs_mul, abs_neg]
          have h2 : |2 * u + t| ≤ 3 := by
            have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos two_pos, heq]; linarith
          nlinarith [abs_nonneg t]
        have hsq : (1 - (u + t) ^ 2) ^ 2 ≤ 9 * |t| ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hut 2; rw [sq_abs] at this; linarith
        by_cases ht0 : t = 0
        · simp [ht0]
        · calc |t|⁻¹ * (1 - (u + t) ^ 2) ^ 2 ≤ |t|⁻¹ * (9 * |t| ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 9 * |t| := by field_simp [abs_ne_zero.mpr ht0]
    · exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (((continuous_abs.tendsto u).eventually (lt_mem_nhds hgt)).mono fun t ht =>
          (hvan t ht.le).1) |>.congr_deriv (hvan u hgt.le).2.symm
  · by_cases h1 : 1 ≤ |u|
    · simp [(hvan u h1).1, (hvan u h1).2]
    · replace h1 := lt_of_not_ge h1
      have hu2 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      have h0 : 0 ≤ 1 - u ^ 2 ∧ 1 - u ^ 2 ≤ 1 := ⟨by linarith, by nlinarith [sq_nonneg u]⟩
      rw [(hin u h1).1, (hin u h1).2, abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul,
        show |(-4 : ℝ)| = 4 by norm_num, abs_of_nonneg h0.1]
      exact ⟨by nlinarith, by nlinarith [abs_nonneg u, h1.le]⟩
  · have hsupp : ∫ u : ℝ, qBump u ^ 2 = ∫ u in Set.Ioc (-1 : ℝ) 1, qBump u ^ 2 := by
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Set.Ioc (-1 : ℝ) 1) fun u hu => by
        have : 1 ≤ |u| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
          rcases hu with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; exact h.le
        simp [(hvan u this).1]).symm
    rw [hsupp, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcongr : ∫ u in (-1 : ℝ)..1, qBump u ^ 2 =
        ∫ u in (-1 : ℝ)..1, (1 - 4 * u ^ 2 + 6 * u ^ 4 - 4 * u ^ 6 + u ^ 8) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), Set.mem_Icc] at hu
        by_cases he : |u| = 1
        · have hu2 : u ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
          rw [(hvan u he.ge).1, show 1 - 4 * u ^ 2 + 6 * u ^ 4 - 4 * u ^ 6 + u ^ 8 =
            (1 - u ^ 2) ^ 4 by ring, hu2]; norm_num
        · have hlt : |u| < 1 := lt_of_le_of_ne (abs_le.mpr hu) he
          rw [(hin u hlt).1]; ring
    rw [hcongr]
    let P : ℝ → ℝ := fun u =>
      u - 4 / 3 * u ^ 3 + 6 / 5 * u ^ 5 - 4 / 7 * u ^ 7 + 1 / 9 * u ^ 9
    have hP : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt P (1 - 4 * u ^ 2 + 6 * u ^ 4 - 4 * u ^ 6 + u ^ 8) u := fun u _ =>
      ((((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).const_mul (4 / 3))).add
        ((hasDerivAt_pow 5 u).const_mul (6 / 5))).sub
        ((hasDerivAt_pow 7 u).const_mul (4 / 7))).add
        ((hasDerivAt_pow 9 u).const_mul (1 / 9)))).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
      ((by fun_prop : Continuous fun x : ℝ =>
        1 - 4 * x ^ 2 + 6 * x ^ 4 - 4 * x ^ 6 + x ^ 8).intervalIntegrable _ _)]
    dsimp only [P]; norm_num

private theorem l2_seq_mink {R : ℝ} (hR : 0 < R) {p q : ℤ → ℝ}
    (hp0 : ∀ n, 0 ≤ p n) (hq0 : ∀ n, 0 ≤ q n)
    (hsp : Summable (fun n => p n ^ 2)) (hsq : Summable (fun n => q n ^ 2)) :
    Summable (fun n => (p n + q n) ^ 2) ∧
    Real.sqrt ((1 / R) * ∑' n, (p n + q n) ^ 2) ≤
      Real.sqrt ((1 / R) * ∑' n, p n ^ 2) + Real.sqrt ((1 / R) * ∑' n, q n ^ 2) := by
  have hpq : Summable (fun n => p n * q n) :=
    (hsp.add hsq).of_nonneg_of_le (fun n => mul_nonneg (hp0 n) (hq0 n))
      fun n => by nlinarith [sq_nonneg (p n - q n)]
  have hsum : Summable (fun n => (p n + q n) ^ 2) := by
    simpa only [add_sq, mul_assoc] using (hsp.add (hpq.mul_left 2)).add hsq
  refine ⟨hsum, ?_⟩
  have hcs : (∑' n, p n * q n) ≤
      Real.sqrt (∑' n, p n ^ 2) * Real.sqrt (∑' n, q n ^ 2) := by
    set A := Real.sqrt (∑' n, p n ^ 2); set B := Real.sqrt (∑' n, q n ^ 2)
    have hA2 : A ^ 2 = ∑' n, p n ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
    have hB2 : B ^ 2 = ∑' n, q n ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
    by_cases hB0 : B = 0
    · have hqz : ∀ n, q n = 0 := fun n => sq_eq_zero_iff.mp (le_antisymm
        (by simpa [← hB2, hB0] using hsq.le_tsum n fun _ _ => sq_nonneg _) (sq_nonneg _))
      simp [hqz, hB0]
    · have h0 : 0 ≤ ∑' n, (B * p n - A * q n) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
      have hexp : (fun n => (B * p n - A * q n) ^ 2) =
          fun n => B ^ 2 * p n ^ 2 + A ^ 2 * q n ^ 2 - 2 * A * B * (p n * q n) := by
        ext n; ring
      rw [hexp, ((hsp.mul_left _).add (hsq.mul_left _)).tsum_sub (hpq.mul_left _),
        (hsp.mul_left _).tsum_add (hsq.mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_mul_left, ← hA2, ← hB2] at h0
      by_cases hA0 : A = 0
      · have hpz : ∀ n, p n = 0 := fun n => sq_eq_zero_iff.mp (le_antisymm
          (by simpa [← hA2, hA0] using hsp.le_tsum n fun _ _ => sq_nonneg _) (sq_nonneg _))
        simp [hpz, hA0]
      · have hAp : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
        have hBp : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
        have : 2 * A * B * (∑' n, p n * q n) ≤ 2 * A * B * (A * B) := by linarith
        exact le_of_mul_le_mul_left this (by positivity)
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt (mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _)),
    Real.sq_sqrt (mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _)),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hsr : Real.sqrt (1 / R) * Real.sqrt (1 / R) = 1 / R := Real.mul_self_sqrt (by positivity)
  have hexp : (∑' n, (p n + q n) ^ 2) =
      (∑' n, p n ^ 2) + 2 * (∑' n, p n * q n) + ∑' n, q n ^ 2 := by
    have : (fun n => (p n + q n) ^ 2) = fun n => p n ^ 2 + 2 * (p n * q n) + q n ^ 2 := by
      ext n; ring
    rw [this, (hsp.add (hpq.mul_left 2)).tsum_add hsq,
      hsp.tsum_add (hpq.mul_left 2), tsum_mul_left]
  have hmid : 2 * (Real.sqrt (1 / R) * Real.sqrt (∑' n, p n ^ 2)) *
      (Real.sqrt (1 / R) * Real.sqrt (∑' n, q n ^ 2)) =
      (1 / R) * (2 * (Real.sqrt (∑' n, p n ^ 2) * Real.sqrt (∑' n, q n ^ 2))) := by
    linear_combination 2 * Real.sqrt (∑' n, p n ^ 2) * Real.sqrt (∑' n, q n ^ 2) * hsr
  rw [hexp, hmid]; nlinarith [show 0 < 1 / R by positivity]

private theorem cayleyArctanSeq_add_smul {R : ℝ} (hR : 0 < R) :
    (∀ {a b : ℝ → ℂ}, MemLp a 2 volume → MemLp b 2 volume → ∀ n : ℤ,
      cayleyArctanSeq R (fun x => a x + b x) n =
        cayleyArctanSeq R a n + cayleyArctanSeq R b n) ∧
    (∀ (c : ℂ) {a : ℝ → ℂ}, MemLp a 2 volume → ∀ n : ℤ,
      cayleyArctanSeq R (fun x => c * a x) n = c * cayleyArctanSeq R a n) := by
  have hΦ : ∀ n : ℤ, MemLp (oscillatoryFactor R ((n : ℝ) / R)) 2 volume :=
    fun n => (oscillatoryFactor_convergence_and_commutator hR n).2.2.1
  refine ⟨fun {a b} ha hb n => ?_, fun c {a} ha n => ?_⟩
  · unfold cayleyArctanSeq; simp_rw [mul_add]
    exact integral_add ((hΦ n).integrable_mul ha) ((hΦ n).integrable_mul hb)
  · unfold cayleyArctanSeq
    simp_rw [show ∀ x, oscillatoryFactor R ((n : ℝ) / R) x * (c * a x) =
      c * (oscillatoryFactor R ((n : ℝ) / R) x * a x) from fun _ => by ring]
    exact integral_const_mul c _

private theorem memLp_bdd_mul {G f : ℝ → ℂ} {M : ℝ} (hf : MemLp f 2 volume)
    (hGm : AEStronglyMeasurable G volume) (hGb : ∀ x : ℝ, ‖G x‖ ≤ M) :
    MemLp (fun x => G x * f x) 2 volume :=
  MemLp.mono' (hf.norm.const_mul M) (hGm.mul hf.1) (Eventually.of_forall fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hGb x) (norm_nonneg _))

private theorem wavepacket_core {x₀ α R : ℝ} (hα : 0 < α) (hR : (2 / α + 2) ^ 2 ≤ R) :
    let L : ℝ := Real.sqrt R
    let c0 : ℝ := (Real.sqrt (256 / 315) * Real.sqrt L)⁻¹
    let h : ℝ → ℂ := fun k =>
      (c0 : ℂ) * Complex.exp (-Complex.I * (x₀ : ℂ) * (k : ℂ)) *
        ((qBump ((k - α * R) / L) : ℝ) : ℂ)
    let z₀ : ℝ := (1 + α ^ 2) * x₀
    let S : ℝ := |x₀| * (2 * α + 1) + 4 * (1 + (α + 1) ^ 2) + (α + 1)
    (Continuous h ∧ Integrable h volume ∧ MemLp h 2 volume ∧ ∫ k : ℝ, ‖h k‖ ^ 2 = 1) ∧
    (∀ k : ℝ, L ≤ |k - α * R| → h k = 0) ∧
    (∀ x : ℝ, x ≠ x₀ →
      ‖(((2 * Real.pi : ℝ) : ℂ))⁻¹ * invFourierLine h x‖ ≤ 2 / (Real.sqrt L * |x - x₀|)) ∧
    (Summable (fun n : ℤ => ((n : ℝ) / R - z₀) ^ 2 * ‖fourierCayleySeq R h n‖ ^ 2) ∧
      (1 / R) * (∑' n : ℤ, ((n : ℝ) / R - z₀) ^ 2 * ‖fourierCayleySeq R h n‖ ^ 2) ≤
        20 * S ^ 2 / R) := by
  intro L c0 h z₀ S
  obtain ⟨hqc, hqdc, hqderiv, hqvan, hqbdd, hqint⟩ := qBump_props
  have hRp : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hLp : 0 < L := Real.sqrt_pos.mpr hRp
  have hL2 : L ^ 2 = R := Real.sq_sqrt hRp.le
  have hL_ge : 2 / α + 2 ≤ L := by
    have := Real.sqrt_le_sqrt hR
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 / α + 2)] at this
  have hL1 : 1 ≤ L := by linarith [show 0 < 2 / α by positivity]
  have hc0p : 0 < c0 := by positivity
  have hc02 : c0 ^ 2 * L = 315 / 256 := by
    dsimp only [c0]; rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hLp.le]
    field_simp [hLp.ne']
  have hne : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r
  have hne' : ∀ a b : ℝ, ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := fun a b => by
    rw [show -Complex.I * (a : ℂ) * (b : ℂ) = Complex.I * ((-a * b : ℝ) : ℂ) by push_cast; ring]
    exact hne _
  have hnorm : ∀ k : ℝ, ‖h k‖ = c0 * |qBump ((k - α * R) / L)| := fun k => by
    dsimp only [h]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0p.le,
      hne', mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsupp : ∀ k : ℝ, L ≤ |k - α * R| → h k = 0 := fun k hk => by
    have h1 : 1 ≤ |(k - α * R) / L| := by
      rw [abs_div, abs_of_pos hLp]; exact (one_le_div hLp).mpr hk
    simp [h, (hqvan _ h1).1]
  have hnotIoc : ∀ {k : ℝ}, k ∉ Set.Ioc (α * R - L) (α * R + L) → L ≤ |k - α * R| := by
    intro k hk; rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hk
    rcases hk with h1 | h1
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hhc : Continuous h := by dsimp only [h]; fun_prop
  have hcpt_int : ∀ {F : ℝ → ℂ}, Continuous F → (∀ k, L ≤ |k - α * R| → F k = 0) →
      Integrable F volume ∧ MemLp F 2 volume := fun {F} hFc hFs => by
    have h1 : Integrable F volume :=
      (integrableOn_iff_integrable_of_support_subset (s := Set.Ioc (α * R - L) (α * R + L))
        fun k hk => by by_contra hni; exact hk (hFs k (hnotIoc hni))).mp
        ((hFc.continuousOn.integrableOn_compact
          (isCompact_Icc (a := α * R - L) (b := α * R + L))).mono_set Set.Ioc_subset_Icc_self)
    have h2 : Integrable (fun k => ‖F k‖ ^ 2) volume :=
      (integrableOn_iff_integrable_of_support_subset (s := Set.Ioc (α * R - L) (α * R + L))
        fun k hk => by by_contra hni; exact hk (by simp [hFs k (hnotIoc hni)])).mp
        (((hFc.norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_Icc (a := α * R - L) (b := α * R + L))).mono_set Set.Ioc_subset_Icc_self)
    exact ⟨h1, (memLp_two_iff_integrable_sq_norm hFc.aestronglyMeasurable).mpr h2⟩
  obtain ⟨hhi, hh2⟩ := hcpt_int hhc hsupp
  have hnorm2 : ∫ k : ℝ, ‖h k‖ ^ 2 = 1 := by
    simp_rw [hnorm, mul_pow, sq_abs]
    have hsc : ∫ t : ℝ, qBump (t / L) ^ 2 = L * ∫ u : ℝ, qBump u ^ 2 := by
      simpa only [div_eq_mul_inv, abs_inv, abs_of_pos hLp, inv_inv, smul_eq_mul] using
        Measure.integral_comp_mul_right (fun u : ℝ => qBump u ^ 2) L⁻¹
    rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self
      (fun t : ℝ => qBump (t / L) ^ 2) (α * R), hsc, hqint, ← mul_assoc, hc02]; norm_num
  refine ⟨⟨hhc, hhi, hh2, hnorm2⟩, hsupp, fun x hx => ?_, ?_⟩
  · have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
    have hinv : invFourierLine h x =
        (c0 : ℂ) * ∫ k in (α * R - L)..(α * R + L),
          ((qBump ((k - α * R) / L) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((x - x₀ : ℝ) : ℂ) * (k : ℂ)) := by
      unfold invFourierLine
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Set.Ioc (α * R - L) (α * R + L))
        (fun k hk => by simp [hsupp k (hnotIoc hk)]),
        ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun k _ => ?_
      dsimp only [h]
      have : Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) *
          Complex.exp (-Complex.I * (x₀ : ℂ) * (k : ℂ)) =
          Complex.exp (Complex.I * ((x - x₀ : ℝ) : ℂ) * (k : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (c0 : ℂ) * ((qBump ((k - α * R) / L) : ℝ) : ℂ) * this
    let U : ℝ → ℂ := fun k => ((qBump ((k - α * R) / L) : ℝ) : ℂ)
    let U' : ℝ → ℂ := fun k => ((qBumpD ((k - α * R) / L) / L : ℝ) : ℂ)
    let ω : ℂ := Complex.I * ((x - x₀ : ℝ) : ℂ)
    have hω0 : ω ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsub)
    let V : ℝ → ℂ := fun k => ω⁻¹ * Complex.exp (ω * (k : ℂ))
    let V' : ℝ → ℂ := fun k => Complex.exp (ω * (k : ℂ))
    have hU : ∀ k ∈ Set.uIcc (α * R - L) (α * R + L), HasDerivAt U (U' k) k := fun k _ =>
      ((hqderiv _).comp k (((hasDerivAt_id k).sub_const (α * R)).div_const L)).ofReal_comp
        |>.congr_deriv (by dsimp [U']; push_cast; ring)
    have hV : ∀ k ∈ Set.uIcc (α * R - L) (α * R + L), HasDerivAt V (V' k) k := fun k _ =>
      ((((hasDerivAt_id k).ofReal_comp.const_mul ω).cexp).const_mul ω⁻¹).congr_deriv
        (by dsimp only [V', id]; rw [Complex.ofReal_one, mul_one, mul_comm (Complex.exp _),
          ← mul_assoc, inv_mul_cancel₀ hω0, one_mul])
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV
      ((by dsimp [U']; fun_prop : Continuous U').intervalIntegrable _ _)
      ((by dsimp [V']; fun_prop : Continuous V').intervalIntegrable _ _)
    have hb1 : U (α * R + L) = 0 := by
      dsimp only [U]; rw [show α * R + L - α * R = L by ring, div_self hLp.ne',
        (hqvan 1 (by norm_num)).1, Complex.ofReal_zero]
    have hb2 : U (α * R - L) = 0 := by
      dsimp only [U]; rw [show α * R - L - α * R = -L by ring, neg_div, div_self hLp.ne',
        (hqvan (-1) (by norm_num)).1, Complex.ofReal_zero]
    rw [hb1, hb2, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
    change invFourierLine h x = (c0 : ℂ) * ∫ k in (α * R - L)..(α * R + L), U k * V' k at hinv
    rw [hinv, hibp, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le, Complex.norm_real, Real.norm_of_nonneg hc0p.le,
      norm_neg]
    have hint_le : ‖∫ k in (α * R - L)..(α * R + L), U' k * V k‖ ≤ 8 / |x - x₀| := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 / (L * |x - x₀|))
        fun k _ => ?_).trans ?_
      · dsimp only [U', V, ω]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hLp,
          norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * ((x - x₀ : ℝ) : ℂ) * (k : ℂ) =
            Complex.I * (((x - x₀) * k : ℝ) : ℂ) by push_cast; ring, hne, mul_one,
          div_eq_mul_inv, mul_assoc, ← mul_inv]
        exact mul_le_mul_of_nonneg_right (hqbdd _).2 (by positivity)
      · rw [show (α * R + L) - (α * R - L) = 2 * L by ring, abs_of_pos (mul_pos two_pos hLp)]
        field_simp [hLp.ne', abs_ne_zero.mpr hsub]; norm_num
    have hcon : (2 * Real.pi)⁻¹ * ((Real.sqrt (256 / 315))⁻¹ * 8) ≤ 2 := by
      have hsq : (9 : ℝ) / 10 ≤ Real.sqrt (256 / 315) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hd : 0 < 2 * Real.pi * Real.sqrt (256 / 315) := by positivity
      rw [show (2 * Real.pi)⁻¹ * ((Real.sqrt (256 / 315))⁻¹ * 8) =
        8 / (2 * Real.pi * Real.sqrt (256 / 315)) by field_simp, div_le_iff₀ hd]
      have hp3 : (3 : ℝ) ≤ Real.pi := by
        have h := Real.sin_le (show (0 : ℝ) ≤ Real.pi / 6 by positivity)
        rw [Real.sin_pi_div_six] at h; linarith
      nlinarith [mul_le_mul hp3 hsq (by norm_num) (by positivity)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hint_le hc0p.le) (by positivity)).trans ?_
    dsimp only [c0]
    have hm := mul_le_mul_of_nonneg_right hcon
      (show 0 ≤ (Real.sqrt L)⁻¹ * |x - x₀|⁻¹ by positivity)
    rw [show (2 * Real.pi)⁻¹ * ((Real.sqrt (256 / 315) * Real.sqrt L)⁻¹ * (8 / |x - x₀|)) =
      (2 * Real.pi)⁻¹ * ((Real.sqrt (256 / 315))⁻¹ * 8) * ((Real.sqrt L)⁻¹ * |x - x₀|⁻¹) by
      rw [mul_inv, div_eq_mul_inv]; ring,
      show 2 / (Real.sqrt L * |x - x₀|) = 2 * ((Real.sqrt L)⁻¹ * |x - x₀|⁻¹) by
      rw [div_eq_mul_inv, mul_inv]]
    exact hm
  · let Ψ : ℝ → ℂ := fun k =>
      let u := (k - α * R) / L
      Complex.I * ((x₀ * (α ^ 2 - (k / R) ^ 2) * qBump u : ℝ) : ℂ) +
        (((L⁻¹ * (1 + (k / R) ^ 2) * qBumpD u + k / R ^ 2 * qBump u) : ℝ) : ℂ)
    let g : ℝ → ℂ := fun k =>
      (c0 : ℂ) * Complex.exp (-Complex.I * (x₀ : ℂ) * (k : ℂ)) * Ψ k
    have hgsupp : ∀ k : ℝ, L ≤ |k - α * R| → g k = 0 := fun k hk => by
      have h1 : 1 ≤ |(k - α * R) / L| := by
        rw [abs_div, abs_of_pos hLp]; exact (one_le_div hLp).mpr hk
      simp [g, Ψ, (hqvan _ h1).1, (hqvan _ h1).2]
    have hΨ_bd : ∀ k : ℝ, |k - α * R| ≤ L → ‖Ψ k‖ ≤ S / L := fun k hk => by
      set u := (k - α * R) / L
      have hu1 : |u| ≤ 1 := by rw [abs_div, abs_of_pos hLp]; exact (div_le_one hLp).mpr hk
      have hkR : k / R = α + u / L := by
        dsimp only [u]; rw [← hL2]; field_simp [hLp.ne']; ring
      have huL : |u / L| ≤ 1 := by
        rw [abs_div, abs_of_pos hLp]; exact (div_le_one hLp).mpr (hu1.trans hL1)
      have hkR_abs : |k / R| ≤ α + 1 := by
        rw [hkR]; exact (abs_add_le _ _).trans (by rw [abs_of_pos hα]; linarith)
      have h1 : |x₀ * (α ^ 2 - (k / R) ^ 2) * qBump u| ≤ |x₀| * (2 * α + 1) / L := by
        rw [abs_mul, abs_mul]
        refine (mul_le_of_le_one_right (by positivity) (hqbdd u).1).trans ?_
        rw [mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x₀)
        rw [hkR, show α ^ 2 - (α + u / L) ^ 2 = -(u / L) * (2 * α + u / L) by ring,
          abs_mul, abs_neg, abs_div, abs_of_pos hLp, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hLp.le
        have h2a : |2 * α + u / L| ≤ 2 * α + 1 :=
          (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity)]; linarith)
        nlinarith [abs_nonneg u, abs_nonneg (2 * α + u / L)]
      have h2 : |L⁻¹ * (1 + (k / R) ^ 2) * qBumpD u| ≤ 4 * (1 + (α + 1) ^ 2) / L := by
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hLp,
          abs_of_pos (by positivity : 0 < 1 + (k / R) ^ 2), div_eq_mul_inv]
        have hsq : (k / R) ^ 2 ≤ (α + 1) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hkR_abs 2
        have hm : (1 + (k / R) ^ 2) * |qBumpD u| ≤ 4 * (1 + (α + 1) ^ 2) := by
          nlinarith [(hqbdd u).2, abs_nonneg (qBumpD u)]
        have := mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hLp.le)
        calc L⁻¹ * (1 + (k / R) ^ 2) * |qBumpD u|
            = (1 + (k / R) ^ 2) * |qBumpD u| * L⁻¹ := by ring
          _ ≤ 4 * (1 + (α + 1) ^ 2) * L⁻¹ := this
      have h3 : |k / R ^ 2 * qBump u| ≤ (α + 1) / L := by
        rw [abs_mul, show k / R ^ 2 = (k / R) / R by ring, abs_div, abs_of_pos hRp]
        refine (mul_le_of_le_one_right (by positivity) (hqbdd u).1).trans ?_
        exact (div_le_div_of_nonneg_left (abs_nonneg _) hLp (by nlinarith)).trans
          (div_le_div_of_nonneg_right hkR_abs hLp.le)
      dsimp only [Ψ]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs]
      have h23 := (abs_add_le (L⁻¹ * (1 + (k / R) ^ 2) * qBumpD u) (k / R ^ 2 * qBump u)).trans
        (add_le_add h2 h3)
      dsimp only [S]; rw [add_div, add_div]; linarith
    have hgc : Continuous g := by dsimp only [g, Ψ]; fun_prop
    have hgb : ∀ k : ℝ, ‖g k‖ ≤ c0 * (S / L) := fun k => by
      by_cases hk : |k - α * R| ≤ L
      · dsimp only [g]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0p.le,
          hne', mul_one]
        exact mul_le_mul_of_nonneg_left (hΨ_bd k hk) hc0p.le
      · rw [hgsupp k (le_of_not_ge hk), norm_zero]; dsimp only [S]; positivity
    have hg2 : MemLp g 2 volume := (hcpt_int hgc hgsupp).2
    let A : ℝ → ℂ := fun k => h k * ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)
    let A' : ℝ → ℂ := fun k => (g k - Complex.I * (z₀ : ℂ) * h k) *
      (((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ))⁻¹
    have hA : ∀ k : ℝ, HasDerivAt A (A' k) k := fun k => by
      have hw : 0 < 1 + k ^ 2 / R ^ 2 := by positivity
      have hws : 0 < Real.sqrt (1 + k ^ 2 / R ^ 2) := Real.sqrt_pos.mpr hw
      have hde := (((hasDerivAt_id k).ofReal_comp.const_mul
        (-Complex.I * (x₀ : ℂ))).cexp).const_mul (c0 : ℂ)
      have hdq := ((hqderiv ((k - α * R) / L)).comp k
        (((hasDerivAt_id k).sub_const (α * R)).div_const L)).ofReal_comp
      have hds := ((((hasDerivAt_pow 2 k).div_const (R ^ 2)).const_add 1).sqrt hw.ne').ofReal_comp
      refine ((hde.mul hdq).mul hds).congr_deriv ?_
      dsimp only [A', g, h, Ψ, z₀]
      have hsqc : (((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)) ^ 2 =
          ((1 + k ^ 2 / R ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hw.le]
      have hwsc : ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hws.ne'
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRp.ne'
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLp.ne'
      dsimp only [Function.comp_def, Pi.mul_apply, id, A', g, h, Ψ, z₀]
      have hsq2 : (((Real.sqrt ((R ^ 2 + k ^ 2) / R ^ 2) : ℝ) : ℂ)) ^ 2 =
          (((R ^ 2 + k ^ 2) / R ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast; field_simp [hwsc, hRc, hLc]
      rw [hsq2]; push_cast; field_simp [hRc]; ring
    have hibp_n : ∀ n : ℤ, ((n : ℝ) / R - z₀) ^ 2 * ‖fourierCayleySeq R h n‖ ^ 2 =
        ‖fourierCayleySeq R g n‖ ^ 2 := fun n => by
      suffices hid : Complex.I * (((n : ℝ) / R - z₀ : ℝ) : ℂ) * fourierCayleySeq R h n =
          -fourierCayleySeq R g n by
        have h2 := congr_arg (fun w : ℂ => ‖w‖ ^ 2) hid
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs, norm_neg] at h2
        exact h2
      have hcut : ∀ F : ℝ → ℂ, (∀ k, L ≤ |k - α * R| → F k = 0) →
          fourierCayleySeq R F n = ∫ k in (α * R - L)..(α * R + L),
            F k * arctanPhaseWeight R n k := fun F hFs => by
        unfold fourierCayleySeq
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := Set.Ioc (α * R - L) (α * R + L))
          (fun k hk => by simp [hFs k (hnotIoc hk)]),
          ← intervalIntegral.integral_of_le (by linarith)]
      rw [hcut h hsupp, hcut g hgsupp]
      let B : ℝ → ℂ := fun k => Complex.exp (Complex.I * (n : ℂ) * (Real.arctan (k / R) : ℂ))
      let B' : ℝ → ℂ := fun k =>
        Complex.I * (((n : ℝ) / R : ℝ) : ℂ) * (((1 + k ^ 2 / R ^ 2 : ℝ) : ℂ))⁻¹ * B k
      have hB : ∀ k ∈ Set.uIcc (α * R - L) (α * R + L), HasDerivAt B (B' k) k := fun k _ => by
        refine (((((hasDerivAt_id k).div_const R).arctan).ofReal_comp).const_mul
          (Complex.I * (n : ℂ))).cexp.congr_deriv ?_
        dsimp only [B', B]; rw [div_pow]; simp only [id]; push_cast
        have hwc : ((1 + k ^ 2 / R ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRp.ne'
        field_simp [hwc, hRc]
      have hwc : Continuous (fun k : ℝ => arctanPhaseWeight R n k) := by
        unfold arctanPhaseWeight
        refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun k =>
          Complex.ofReal_ne_zero.mpr (by positivity))
      have hAc : Continuous A' := by
        dsimp only [A']
        exact (hgc.sub (continuous_const.mul hhc)).mul (Continuous.inv₀ (by fun_prop) fun k =>
          Complex.ofReal_ne_zero.mpr (by positivity))
      have hBc : Continuous B' := by
        dsimp only [B', B]
        exact (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun k =>
          Complex.ofReal_ne_zero.mpr (by positivity))).mul (by fun_prop)
      have hib := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun k _ => hA k) hB
        (hAc.intervalIntegrable _ _) (hBc.intervalIntegrable _ _)
      have hend1 : h (α * R + L) = 0 :=
        hsupp _ (by rw [show α * R + L - α * R = L by ring, abs_of_pos hLp])
      have hend2 : h (α * R - L) = 0 :=
        hsupp _ (by rw [show α * R - L - α * R = -L by ring, abs_neg, abs_of_pos hLp])
      simp only [A, hend1, hend2, zero_mul, sub_zero, zero_sub] at hib
      have hlhs : ∫ k in (α * R - L)..(α * R + L),
          h k * ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ) * B' k =
          Complex.I * (((n : ℝ) / R : ℝ) : ℂ) *
            ∫ k in (α * R - L)..(α * R + L), h k * arctanPhaseWeight R n k := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun k _ => ?_
        dsimp only [B', arctanPhaseWeight]
        change h k * ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ) *
            (Complex.I * (((n : ℝ) / R : ℝ) : ℂ) * (((1 + k ^ 2 / R ^ 2 : ℝ) : ℂ))⁻¹ * B k) =
          Complex.I * (((n : ℝ) / R : ℝ) : ℂ) *
            (h k * (B k * (((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ))⁻¹))
        have hw : 0 < 1 + k ^ 2 / R ^ 2 := by positivity
        have hwsc : ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne'
        rw [show ((1 + k ^ 2 / R ^ 2 : ℝ) : ℂ) =
          (((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)) ^ 2 by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hw.le]]
        field_simp [hwsc]
      have hrhs : ∫ k in (α * R - L)..(α * R + L), A' k * B k =
          (∫ k in (α * R - L)..(α * R + L), g k * arctanPhaseWeight R n k) -
            Complex.I * (z₀ : ℂ) *
              ∫ k in (α * R - L)..(α * R + L), h k * arctanPhaseWeight R n k := by
        have heq : ∀ k : ℝ, A' k * B k = g k * arctanPhaseWeight R n k -
            Complex.I * (z₀ : ℂ) * (h k * arctanPhaseWeight R n k) := fun k => by
          dsimp only [A', arctanPhaseWeight]
          change (g k - Complex.I * (z₀ : ℂ) * h k) *
              (((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ))⁻¹ * B k =
            g k * (B k * (((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ))⁻¹) -
              Complex.I * (z₀ : ℂ) * (h k * (B k * (((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ))⁻¹))
          ring
        simp_rw [heq]
        have hi1 : IntervalIntegrable (fun k => g k * arctanPhaseWeight R n k)
            volume (α * R - L) (α * R + L) := (Continuous.mul hgc hwc).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun k => h k * arctanPhaseWeight R n k)
            volume (α * R - L) (α * R + L) := (Continuous.mul hhc hwc).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 (hi2.const_mul _),
          intervalIntegral.integral_const_mul]
      rw [hlhs, hrhs] at hib
      push_cast at hib ⊢; linear_combination hib
    simp_rw [hibp_n]
    have hpg := (fourierCayley_isometry_and_parity hRp hg2).1
    refine ⟨hpg.summable, ?_⟩
    rw [hpg.tsum_eq, show (1 / R) * (2 * Real.pi * R * ∫ k, ‖g k‖ ^ 2) =
      2 * Real.pi * ∫ k, ‖g k‖ ^ 2 by field_simp [hRp.ne']]
    have hint_g : ∫ k : ℝ, ‖g k‖ ^ 2 ≤ 2 * L * (c0 * (S / L)) ^ 2 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Set.Ioc (α * R - L) (α * R + L))
        (fun k hk => by simp [hgsupp k (hnotIoc hk)])]
      refine (setIntegral_mono_on ((memLp_two_iff_integrable_sq_norm hg2.1).mp hg2).integrableOn
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun k _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hgb k) 2).trans ?_
      rw [MeasureTheory.setIntegral_const, smul_eq_mul,
        show volume.real (Set.Ioc (α * R - L) (α * R + L)) = 2 * L by
          rw [Real.volume_real_Ioc_of_le (by linarith)]; ring]
    have hval : 2 * Real.pi * (2 * L * (c0 * (S / L)) ^ 2) ≤ 20 * S ^ 2 / R := by
      rw [show 2 * L * (c0 * (S / L)) ^ 2 = 2 * (c0 ^ 2 * L) * (S ^ 2 / L ^ 2) by
        field_simp [hLp.ne'], hc02, hL2,
        show 2 * Real.pi * (2 * (315 / 256) * (S ^ 2 / R)) =
          (315 / 64 * Real.pi) * (S ^ 2 / R) by ring, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four])
        (div_nonneg (sq_nonneg S) hRp.le)
    exact (mul_le_mul_of_nonneg_left hint_g Real.two_pi_pos.le).trans hval

private theorem integral_inv_sq_tail {δ : ℝ} (hδ : 0 < δ) (x₀ : ℝ) :
    IntegrableOn (fun x : ℝ => (x - x₀)⁻¹ ^ 2) {x : ℝ | δ < |x - x₀|} volume ∧
    ∫ x in {x : ℝ | δ < |x - x₀|}, (x - x₀)⁻¹ ^ 2 = 2 / δ := by
  have hcongr : ∀ t ∈ Set.Ioi δ, t ^ (-2 : ℝ) = t⁻¹ ^ 2 := fun t (ht : δ < t) => by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (hδ.trans ht).le, Real.rpow_natCast, inv_pow]
  have hp1 : IntegrableOn (fun t : ℝ => t⁻¹ ^ 2) (Set.Ioi δ) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hδ).congr_fun hcongr measurableSet_Ioi
  have hpi : ∫ t in Set.Ioi δ, t⁻¹ ^ 2 = δ⁻¹ := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_rpow_of_lt (by norm_num) hδ,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
  have hset0 : {t : ℝ | δ < |t|} = Set.Iio (-δ) ∪ Set.Ioi δ := by
    ext t; simp only [Set.mem_ofPred, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    exact ⟨fun h => h.elim Or.inr fun h' => Or.inl (by linarith),
      fun h => h.elim (fun h' => Or.inr (by linarith)) Or.inl⟩
  let gp : ℝ → ℝ := Set.indicator (Set.Ioi δ) fun u : ℝ => u⁻¹ ^ 2
  let gn : ℝ → ℝ := Set.indicator (Set.Iio (-δ)) fun t : ℝ => t⁻¹ ^ 2
  have hneg_pt : ∀ t : ℝ, gp (-t) = gn t := fun t => by
    dsimp only [gp, gn]; by_cases ht : t < -δ
    · rw [Set.indicator_of_mem (show -t ∈ Set.Ioi δ from by rw [Set.mem_Ioi]; linarith),
        Set.indicator_of_mem (Set.mem_Iio.mpr ht), inv_neg, even_two.neg_pow]
    · rw [Set.indicator_of_notMem (show -t ∉ Set.Ioi δ from by rw [Set.mem_Ioi]; linarith),
        Set.indicator_of_notMem (fun hm => ht (Set.mem_Iio.mp hm))]
  have hn1 : IntegrableOn (fun t : ℝ => t⁻¹ ^ 2) (Set.Iio (-δ)) volume :=
    (integrable_indicator_iff measurableSet_Iio).mp
      (((hp1.integrable_indicator measurableSet_Ioi).comp_neg).congr
        (Eventually.of_forall hneg_pt))
  have hni : ∫ t in Set.Iio (-δ), t⁻¹ ^ 2 = δ⁻¹ := by
    have heq : (∫ t : ℝ, gn t) = ∫ t : ℝ, gp (-t) :=
      integral_congr_ae (Eventually.of_forall fun t => (hneg_pt t).symm)
    rw [← MeasureTheory.integral_indicator measurableSet_Iio]; change (∫ t, gn t) = _
    rw [heq, MeasureTheory.integral_neg_eq_self gp,
      MeasureTheory.integral_indicator measurableSet_Ioi, hpi]
  have h0 : IntegrableOn (fun t : ℝ => t⁻¹ ^ 2) {t : ℝ | δ < |t|} volume := by
    rw [hset0]; exact hn1.union hp1
  have hi0 : ∫ t in {t : ℝ | δ < |t|}, t⁻¹ ^ 2 = 2 / δ := by
    rw [hset0, setIntegral_union (Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith)
      measurableSet_Ioi hn1 hp1, hni, hpi]; ring
  have hms : MeasurableSet {x : ℝ | δ < |x - x₀|} :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).measurableSet
  have hms0 : MeasurableSet {t : ℝ | δ < |t|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  let g0 : ℝ → ℝ := Set.indicator {t : ℝ | δ < |t|} fun t : ℝ => t⁻¹ ^ 2
  let gx : ℝ → ℝ := Set.indicator {x : ℝ | δ < |x - x₀|} fun x : ℝ => (x - x₀)⁻¹ ^ 2
  have hind : ∀ x : ℝ, g0 (x - x₀) = gx x := fun x => by
    dsimp only [g0, gx]; by_cases hx : δ < |x - x₀|
    · rw [Set.indicator_of_mem (show x - x₀ ∈ {t : ℝ | δ < |t|} from hx),
        Set.indicator_of_mem (show x ∈ {y : ℝ | δ < |y - x₀|} from hx)]
    · rw [Set.indicator_of_notMem (show x - x₀ ∉ {t : ℝ | δ < |t|} from hx),
        Set.indicator_of_notMem (show x ∉ {y : ℝ | δ < |y - x₀|} from hx)]
  refine ⟨(integrable_indicator_iff hms).mp
    (((h0.integrable_indicator hms0).comp_sub_right x₀).congr (Eventually.of_forall hind)), ?_⟩
  have heq : (∫ x : ℝ, gx x) = ∫ x : ℝ, g0 (x - x₀) :=
    integral_congr_ae (Eventually.of_forall fun x => (hind x).symm)
  rw [← MeasureTheory.integral_indicator hms]; change (∫ x, gx x) = _
  rw [heq, MeasureTheory.integral_sub_right_eq_self g0 x₀,
    MeasureTheory.integral_indicator hms0, hi0]

private theorem l2_seq_rev_tri {R B η ε : ℝ} (hR : 0 < R) (hB0 : 0 ≤ B) (hη : 0 < η)
    (hη_eq : η = ε / (8 * Real.pi)) {w : ℂ} {c u e1 e2 : ℤ → ℂ}
    (htri : ∀ n, ‖w * c n‖ ≤ ‖u n‖ + (‖e1 n‖ + ‖e2 n‖))
    (hsc : Summable (fun n => ‖c n‖ ^ 2) ∧ (1 / R) * (∑' n, ‖c n‖ ^ 2) = 2 * Real.pi)
    (hsu : Summable (fun n => ‖u n‖ ^ 2) ∧
      (1 / R) * (∑' n, ‖u n‖ ^ 2) ≤ (B * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2)
    (hs1 : Summable (fun n => ‖e1 n‖ ^ 2) ∧ (1 / R) * (∑' n, ‖e1 n‖ ^ 2) ≤ 4 * Real.pi * η ^ 2)
    (hs2 : Summable (fun n => ‖e2 n‖ ^ 2) ∧ (1 / R) * (∑' n, ‖e2 n‖ ^ 2) ≤ 4 * Real.pi * η ^ 2) :
    2 * Real.pi * ‖w‖ - ε ≤ B := by
  obtain ⟨hs12, hm12⟩ :=
    l2_seq_mink hR (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hs1.1 hs2.1
  obtain ⟨hsu12, hmu⟩ := l2_seq_mink hR (fun _ => norm_nonneg _)
    (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) hsu.1 hs12
  have hsa : Summable (fun n => ‖w * c n‖ ^ 2) := by
    simpa only [norm_mul, mul_pow] using hsc.1.mul_left (‖w‖ ^ 2)
  set Na := Real.sqrt ((1 / R) * ∑' n, ‖w * c n‖ ^ 2)
  set Nu := Real.sqrt ((1 / R) * ∑' n, ‖u n‖ ^ 2)
  set N1 := Real.sqrt ((1 / R) * ∑' n, ‖e1 n‖ ^ 2)
  set N2 := Real.sqrt ((1 / R) * ∑' n, ‖e2 n‖ ^ 2)
  have h0 : Na ≤ Real.sqrt ((1 / R) * ∑' n, (‖u n‖ + (‖e1 n‖ + ‖e2 n‖)) ^ 2) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Summable.tsum_le_tsum (fun n => pow_le_pow_left₀ (norm_nonneg _) (htri n) 2)
        hsa hsu12) (by positivity))
  have hNa : Na = Real.sqrt (2 * Real.pi) * ‖w‖ := by
    dsimp only [Na]; simp_rw [norm_mul, mul_pow]
    rw [tsum_mul_left, show (1 / R) * (‖w‖ ^ 2 * ∑' n, ‖c n‖ ^ 2) =
      ‖w‖ ^ 2 * ((1 / R) * ∑' n, ‖c n‖ ^ 2) by ring, hsc.2, mul_comm (‖w‖ ^ 2),
      Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq (norm_nonneg _)]
  have hN1 : N1 ≤ 2 * Real.sqrt Real.pi * η := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt Real.pi * η)]
    exact Real.sqrt_le_sqrt (hs1.2.trans (le_of_eq (by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring)))
  have hN2 : N2 ≤ 2 * Real.sqrt Real.pi * η := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt Real.pi * η)]
    exact Real.sqrt_le_sqrt (hs2.2.trans (le_of_eq (by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring)))
  have hNu : Nu ≤ B * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [← Real.sqrt_sq (mul_nonneg hB0 (by positivity))]; exact Real.sqrt_le_sqrt hsu.2
  have hmul := mul_le_mul_of_nonneg_left
    (show Na - N1 - N2 ≤ B * (Real.sqrt (2 * Real.pi))⁻¹ by linarith)
    (Real.sqrt_nonneg (2 * Real.pi))
  rw [show Real.sqrt (2 * Real.pi) * (B * (Real.sqrt (2 * Real.pi))⁻¹) = B by
      rw [mul_comm B, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne',
        one_mul],
    mul_sub, mul_sub, hNa, ← mul_assoc, Real.mul_self_sqrt Real.two_pi_pos.le] at hmul
  have herr : Real.sqrt (2 * Real.pi) * (2 * Real.sqrt Real.pi * η) ≤ ε / 2 := by
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_mul two_pos.le,
      show Real.sqrt 2 * Real.sqrt Real.pi * (2 * Real.sqrt Real.pi * η) =
        Real.sqrt 2 * (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * η) by ring,
      Real.mul_self_sqrt Real.pi_pos.le, hη_eq,
      show 2 * Real.pi * (ε / (8 * Real.pi)) = ε / 4 by field_simp [Real.pi_pos.ne']; ring]
    have hεp : 0 < ε := by
      have := mul_pos hη (show (0 : ℝ) < 8 * Real.pi by positivity)
      rwa [hη_eq, div_mul_cancel₀ _ (by positivity)] at this
    linarith [mul_le_mul_of_nonneg_right hs2 (show 0 ≤ ε / 4 by positivity)]
  linarith [mul_le_mul_of_nonneg_left hN1 (Real.sqrt_nonneg (2 * Real.pi)),
    mul_le_mul_of_nonneg_left hN2 (Real.sqrt_nonneg (2 * Real.pi))]

private theorem wavepacket_lower_bound {G : ℝ → ℂ} {M : ℝ} (hGc : Continuous G)
    (hGb : ∀ x : ℝ, ‖G x‖ ≤ M) {x₀ α : ℝ} (_hx₀ : x₀ ≠ 0) (hα : 0 < α) :
    let z₀ : ℝ := (1 + α ^ 2) * x₀
    (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      2 * Real.pi * ‖G x₀ - G z₀‖ - ε ≤ operatorNorm G R) ∧
    (∀ β : ℝ, α < β → ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      2 * Real.pi * ‖G x₀ - G z₀‖ - ε ≤ cutoffOperatorNorm G R (β * R)) := by
  intro z₀
  have hM0 : 0 ≤ M := (norm_nonneg (G 0)).trans (hGb 0)
  have hcut_lb : ∀ β : ℝ, α < β → ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      2 * Real.pi * ‖G x₀ - G z₀‖ - ε ≤ cutoffOperatorNorm G R (β * R) := by
    intro β hαβ ε hε
    set η : ℝ := ε / (8 * Real.pi)
    have hη : 0 < η := by positivity
    obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousAt_iff.mp (hGc.continuousAt (x := x₀)) η hη
    obtain ⟨δ₂, hδ₂, hc2⟩ := Metric.continuousAt_iff.mp (hGc.continuousAt (x := z₀)) η hη
    set δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    let S : ℝ := |x₀| * (2 * α + 1) + 4 * (1 + (α + 1) ^ 2) + (α + 1)
    set R₀ : ℝ := max ((2 / α + 2) ^ 2)
      (max ((β - α)⁻¹ ^ 2 + 1)
        (max ((64 * (2 * M + 1) ^ 2 / (δ * η ^ 2)) ^ 2 + 1)
          (20 * (2 * M + 1) ^ 2 * S ^ 2 / (2 * Real.pi * δ ^ 2 * η ^ 2) + 1)))
    filter_upwards [eventually_ge_atTop R₀] with R hRR
    have hR_core : (2 / α + 2) ^ 2 ≤ R := (le_max_left _ _).trans hRR
    have hRR' := (le_max_right _ _).trans hRR
    have hR_β : (β - α)⁻¹ ^ 2 + 1 ≤ R := (le_max_left _ _).trans hRR'
    have hRR'' := (le_max_right _ _).trans hRR'
    have hR_x : (64 * (2 * M + 1) ^ 2 / (δ * η ^ 2)) ^ 2 + 1 ≤ R :=
      (le_max_left _ _).trans hRR''
    have hR_z : 20 * (2 * M + 1) ^ 2 * S ^ 2 / (2 * Real.pi * δ ^ 2 * η ^ 2) + 1 ≤ R :=
      (le_max_right _ _).trans hRR''
    have hRp : 0 < R := lt_of_lt_of_le (by positivity) hR_core
    obtain ⟨⟨_, hhi, hh2, hhn2⟩, hsupp, hx_dec, hzs, hz_bd⟩ :=
      wavepacket_core (x₀ := x₀) hα hR_core
    set L : ℝ := Real.sqrt R
    have hLp : 0 < L := Real.sqrt_pos.mpr hRp
    have hL2 : L ^ 2 = R := Real.sq_sqrt hRp.le
    set h : ℝ → ℂ := fun k =>
      (((Real.sqrt (256 / 315) * Real.sqrt L)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (x₀ : ℂ) * (k : ℂ)) * ((qBump ((k - α * R) / L) : ℝ) : ℂ)
    have hband : ∀ k : ℝ, β * R < |k| → h k = 0 := fun k hk => by
      apply hsupp; by_contra hlt; push Not at hlt
      have h1 : (β - α)⁻¹ < L := by
        rw [← Real.sqrt_sq (inv_nonneg.mpr (sub_pos.mpr hαβ).le)]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hLβ : L < (β - α) * R := by
        have := mul_lt_mul_of_pos_right ((inv_lt_iff_one_lt_mul₀' (sub_pos.mpr hαβ)).mp h1) hLp
        rwa [one_mul, mul_assoc, ← sq, hL2] at this
      have habs := (abs_add_le (α * R) (k - α * R)).trans_lt
        (add_lt_add_of_le_of_lt (le_of_eq (abs_of_pos (mul_pos hα hRp))) (hlt.trans hLβ))
      rw [add_sub_cancel] at habs; linarith
    obtain ⟨_, hfi2, hf_norm2, hca_eq_raw⟩ :=
      bandlimited_inv_props (mul_pos (hα.trans hαβ) hRp).le hh2 hband
    have hinv_comm : ∀ x : ℝ,
        (∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * h k) = invFourierLine h x :=
      fun x => integral_congr_ae (Eventually.of_forall fun k => by
        dsimp only; rw [mul_right_comm Complex.I (k : ℂ) (x : ℂ)])
    simp_rw [hinv_comm] at hfi2 hf_norm2 hca_eq_raw
    have hca_eq : ∀ n : ℤ, cayleyArctanSeq R
        (fun x => (((2 * Real.pi : ℝ) : ℂ))⁻¹ * invFourierLine h x) n =
        fourierCayleySeq R h n := hca_eq_raw hRp
    set f : ℝ → ℂ := fun x => (((2 * Real.pi : ℝ) : ℂ))⁻¹ * invFourierLine h x
    have hf_sq : (eLpNorm f 2 volume).toReal ^ 2 = (2 * Real.pi)⁻¹ := by
      rw [hf_norm2, hhn2, mul_one]
    have hf_n : (eLpNorm f 2 volume).toReal = (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hf_sq, Real.sqrt_inv]
    have hGf_mem : MemLp (fun x => (G x - G x₀) * f x) 2 volume :=
      memLp_bdd_mul (M := 2 * M) hfi2 (hGc.sub continuous_const).aestronglyMeasurable
        fun x => (norm_sub_le _ _).trans (by linarith [hGb x, hGb x₀])
    have hx_err : (1 / R) *
        (∑' n : ℤ, ‖cayleyArctanSeq R (fun x => (G x - G x₀) * f x) n‖ ^ 2) ≤
        4 * Real.pi * η ^ 2 := by
      rw [(cayleyArctan_isometry_and_parity hRp hGf_mem).2.1, memLp_two_toReal_sq hGf_mem]
      have hms : MeasurableSet {x : ℝ | δ < |x - x₀|} :=
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).measurableSet
      obtain ⟨ht_int, ht_eq⟩ := integral_inv_sq_tail hδ x₀
      have htail_x : ∫ x in {x : ℝ | δ < |x - x₀|}, ‖f x‖ ^ 2 ≤ 8 / (L * δ) := by
        refine (setIntegral_mono_on
          ((memLp_two_iff_integrable_sq_norm hfi2.1).mp hfi2).integrableOn
          (ht_int.const_mul (4 / L)) hms fun x hx => ?_).trans ?_
        · have hne : x ≠ x₀ := fun he => by
            change δ < |x - x₀| at hx; rw [he, sub_self, abs_zero] at hx; linarith
          refine (pow_le_pow_left₀ (norm_nonneg _) (hx_dec x hne) 2).trans (le_of_eq ?_)
          rw [div_pow, mul_pow, Real.sq_sqrt hLp.le, sq_abs, div_eq_mul_inv, mul_inv,
            inv_pow]; ring
        · rw [integral_const_mul, ht_eq]; field_simp [hLp.ne', hδ.ne']; norm_num
      have hint := (memLp_two_iff_integrable_sq_norm hGf_mem.1).mp hGf_mem
      have hintf := (memLp_two_iff_integrable_sq_norm hfi2.1).mp hfi2
      rw [← integral_add_compl hms hint]
      have h1 : ∫ x in {x : ℝ | δ < |x - x₀|}, ‖(G x - G x₀) * f x‖ ^ 2 ≤
          (2 * M) ^ 2 * (8 / (L * δ)) :=
        (setIntegral_mono_on hint.integrableOn (hintf.integrableOn.const_mul ((2 * M) ^ 2)) hms
          fun x _ => by
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _)
                ((norm_sub_le _ _).trans (by linarith [hGb x, hGb x₀])) 2) (sq_nonneg _)).trans
          (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left htail_x (sq_nonneg _))
      have h2 : ∫ x in {x : ℝ | δ < |x - x₀|}ᶜ, ‖(G x - G x₀) * f x‖ ^ 2 ≤
          η ^ 2 * (2 * Real.pi)⁻¹ :=
        (setIntegral_mono_on hint.integrableOn (hintf.integrableOn.const_mul (η ^ 2)) hms.compl
          fun x hx => by
            have hle : |x - x₀| ≤ δ := le_of_not_gt hx
            have hGx : ‖G x - G x₀‖ ≤ η := by
              simpa [dist_eq_norm, Real.dist_eq] using
                (hc1 (hle.trans_lt
                  ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)))).le
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hGx 2)
              (sq_nonneg _)).trans
          (by rw [integral_const_mul, ← hf_sq, memLp_two_toReal_sq hfi2]
              exact mul_le_mul_of_nonneg_left
                (setIntegral_le_integral hintf (Eventually.of_forall fun _ => sq_nonneg _))
                (sq_nonneg η))
      have hL_big : 64 * (2 * M + 1) ^ 2 / (δ * η ^ 2) ≤ L := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 64 * (2 * M + 1) ^ 2 / (δ * η ^ 2))]
        exact Real.sqrt_le_sqrt (by linarith)
      have hts : (2 * M) ^ 2 * (8 / (L * δ)) ≤ η ^ 2 / (2 * Real.pi) := by
        have hts8 : (2 * M) ^ 2 * (8 / (L * δ)) ≤ η ^ 2 / 8 := by
          rw [← mul_div_assoc, div_le_iff₀ (mul_pos hLp hδ)]
          have hm := mul_le_mul_of_nonneg_right hL_big (mul_pos hδ (sq_pos_of_pos hη)).le
          rw [div_mul_cancel₀ _ (by positivity)] at hm
          have hM2 : (2 * M) ^ 2 ≤ (2 * M + 1) ^ 2 := by nlinarith
          have : η ^ 2 / 8 * (L * δ) = L * (δ * η ^ 2) / 8 := by ring
          linarith
        exact hts8.trans (div_le_div_of_nonneg_left (sq_nonneg η) Real.two_pi_pos
          (by linarith [Real.pi_le_four]))
      refine (mul_le_mul_of_nonneg_left (add_le_add (h1.trans hts) h2)
        (sq_nonneg (2 * Real.pi))).trans (le_of_eq ?_)
      field_simp [Real.two_pi_pos.ne']; ring
    have hsf := cayleyArctan_isometry_and_parity hRp hfi2
    have hz_err : Summable (fun n : ℤ => ‖(G ((n : ℝ) / R) - G z₀) * cayleyArctanSeq R f n‖ ^ 2) ∧
        (1 / R) * (∑' n : ℤ, ‖(G ((n : ℝ) / R) - G z₀) * cayleyArctanSeq R f n‖ ^ 2) ≤
          4 * Real.pi * η ^ 2 := by
      have hpt : ∀ n : ℤ, ‖(G ((n : ℝ) / R) - G z₀) * cayleyArctanSeq R f n‖ ^ 2 ≤
          η ^ 2 * ‖cayleyArctanSeq R f n‖ ^ 2 +
            ((2 * M) ^ 2 / δ ^ 2) * (((n : ℝ) / R - z₀) ^ 2 * ‖fourierCayleySeq R h n‖ ^ 2) := by
        intro n; rw [norm_mul, mul_pow]
        by_cases hd : |(n : ℝ) / R - z₀| < δ
        · have hGn : ‖G ((n : ℝ) / R) - G z₀‖ ≤ η := by
            simpa [dist_eq_norm, Real.dist_eq] using (hc2 (hd.trans
              ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)))).le
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hGn 2)
            (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
        · rw [hca_eq n]
          have h1 : 1 ≤ ((n : ℝ) / R - z₀) ^ 2 / δ ^ 2 :=
            (one_le_div (sq_pos_of_pos hδ)).mpr
              (by
                rw [← sq_abs ((n : ℝ) / R - z₀)]
                exact pow_le_pow_left₀ hδ.le (le_of_not_gt hd) 2)
          have hGn : ‖G ((n : ℝ) / R) - G z₀‖ ^ 2 ≤ (2 * M) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sub_le _ _).trans (by linarith [hGb ((n : ℝ) / R), hGb z₀])) 2
          refine le_add_of_nonneg_of_le (by positivity) ?_
          have hm := mul_le_mul hGn h1 zero_le_one (sq_nonneg _)
          have := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖fourierCayleySeq R h n‖)
          linarith [show (2 * M) ^ 2 * (((n : ℝ) / R - z₀) ^ 2 / δ ^ 2) *
              ‖fourierCayleySeq R h n‖ ^ 2 =
            (2 * M) ^ 2 / δ ^ 2 * (((n : ℝ) / R - z₀) ^ 2 * ‖fourierCayleySeq R h n‖ ^ 2) by ring]
      have hdom := (hsf.1.mul_left (η ^ 2)).add (hzs.mul_left ((2 * M) ^ 2 / δ ^ 2))
      have hsm := hdom.of_nonneg_of_le (fun _ => sq_nonneg _) hpt
      refine ⟨hsm, ?_⟩
      have hts := mul_le_mul_of_nonneg_left (hsm.tsum_le_tsum hpt hdom)
        (show (0 : ℝ) ≤ 1 / R by positivity)
      rw [Summable.tsum_add (hsf.1.mul_left _) (hzs.mul_left _),
        tsum_mul_left, tsum_mul_left, mul_add,
        show (1 / R) * (η ^ 2 * ∑' n : ℤ, ‖cayleyArctanSeq R f n‖ ^ 2) =
          η ^ 2 * ((1 / R) * ∑' n : ℤ, ‖cayleyArctanSeq R f n‖ ^ 2) by ring, hsf.2.1, hf_sq,
        show (1 / R) * ((2 * M) ^ 2 / δ ^ 2 *
            ∑' n : ℤ, ((n : ℝ) / R - z₀) ^ 2 * ‖fourierCayleySeq R h n‖ ^ 2) =
          (2 * M) ^ 2 / δ ^ 2 * ((1 / R) *
            ∑' n : ℤ, ((n : ℝ) / R - z₀) ^ 2 * ‖fourierCayleySeq R h n‖ ^ 2) by ring] at hts
      have ht1 : η ^ 2 * ((2 * Real.pi) ^ 2 * (2 * Real.pi)⁻¹) = 2 * Real.pi * η ^ 2 := by
        field_simp [Real.two_pi_pos.ne']
      have ht2 : (2 * M) ^ 2 / δ ^ 2 * (20 * S ^ 2 / R) ≤ 2 * Real.pi * η ^ 2 := by
        rw [div_mul_div_comm, div_le_iff₀ (mul_pos (sq_pos_of_pos hδ) hRp)]
        have hR' := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi * δ ^ 2 * η ^ 2)).mp
          (show 20 * (2 * M + 1) ^ 2 * S ^ 2 / (2 * Real.pi * δ ^ 2 * η ^ 2) ≤ R by linarith)
        have hM2 : 20 * (2 * M) ^ 2 * S ^ 2 ≤ 20 * (2 * M + 1) ^ 2 * S ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)) (sq_nonneg S)
        linarith [show 2 * Real.pi * η ^ 2 * (δ ^ 2 * R) =
          R * (2 * Real.pi * δ ^ 2 * η ^ 2) by ring,
          show (2 * M) ^ 2 * (20 * S ^ 2) = 20 * (2 * M) ^ 2 * S ^ 2 by ring]
      linarith [mul_le_mul_of_nonneg_left hz_bd (show 0 ≤ (2 * M) ^ 2 / δ ^ 2 by positivity)]
    have hcut_le := cutoffOperatorNorm_le_operatorNorm hGc.aestronglyMeasurable hGb hRp
      (mul_pos (hα.trans hαβ) hRp).le
    by_cases hpos : 0 < 2 * Real.pi * ‖G x₀ - G z₀‖ - ε
    · obtain ⟨_, hcomm_eq, hcomm_hb⟩ :=
        commutator_repr_and_bound hGc.aestronglyMeasurable hGb hRp
      obtain ⟨hca_add, hca_smul⟩ := cayleyArctanSeq_add_smul hRp
      refine le_csInf ⟨4 * Real.pi * M, hcomm_hb.1, fun h' hh' hs' =>
        hcomm_hb.2 _ (bandlimited_inv_props (mul_pos (hα.trans hαβ) hRp).le hh' hs').2.1⟩ ?_
      rintro B ⟨hB0, hB⟩
      have hfB := hB h hh2 hband; simp_rw [hinv_comm] at hfB
      set a : ℤ → ℂ := fun n => (G x₀ - G z₀) * cayleyArctanSeq R f n
      set u : ℤ → ℂ := fun n => ∫ y : ℝ, integralKernel G R ((n : ℝ) / R) y * f y
      set e1 : ℤ → ℂ := fun n => cayleyArctanSeq R (fun x => (G x - G x₀) * f x) n
      set e2 : ℤ → ℂ := fun n => (G ((n : ℝ) / R) - G z₀) * cayleyArctanSeq R f n
      have hGf : MemLp (fun x => G x * f x) 2 volume :=
        memLp_bdd_mul hfi2 hGc.aestronglyMeasurable hGb
      have htri : ∀ n : ℤ, ‖a n‖ ≤ ‖u n‖ + (‖e1 n‖ + ‖e2 n‖) := fun n => by
        have hlin : e1 n = cayleyArctanSeq R (fun x => G x * f x) n -
            G x₀ * cayleyArctanSeq R f n := by
          have := (hca_add hGf (hfi2.const_mul (-G x₀)) n).trans
            (congr_arg (_ + ·) (hca_smul (-G x₀) hfi2 n))
          dsimp only [e1]
          have hfn : (fun x => (G x - G x₀) * f x) = fun x => G x * f x + (-G x₀) * f x := by
            ext x; ring
          rw [hfn, this, sub_eq_add_neg, neg_mul]
        have hid : a n = u n - e1 n + e2 n := by
          dsimp only [a, u, e2]; rw [(hcomm_eq f hfi2 n).2, hlin]; ring
        rw [hid]
        exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
          (by rw [add_assoc])
      exact l2_seq_rev_tri hRp hB0 hη rfl htri
        ⟨hsf.1, by rw [hsf.2.1, hf_sq]; field_simp [Real.two_pi_pos.ne']⟩
        ⟨(hcomm_hb.2 f hfi2).1, by rw [← hf_n]; simpa only [u, f, mul_pow] using hfB.2⟩
        ⟨(cayleyArctan_isometry_and_parity hRp hGf_mem).1, hx_err⟩ hz_err
    · exact (le_of_not_gt hpos).trans hcut_le.1
  refine ⟨fun ε hε => ?_, hcut_lb⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hcut_lb (α + 1) (by linarith) ε hε] with R hR hlb
  exact hlb.trans (cutoffOperatorNorm_le_operatorNorm hGc.aestronglyMeasurable hGb hR
    (by positivity)).2.1

private theorem not_main :
    ¬ (∃ G : ℝ → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) G ∧
        (∃ M : ℝ, ∀ x : ℝ, ‖G x‖ ≤ M) ∧
        (∃ x y : ℝ, G x ≠ G y) ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ R₀ : ℝ, 0 < R₀ ∧
            ∀ R : ℝ, R₀ ≤ R → OMA.S_mo_481206.HasOperatorNormBound G R ε) := by
  rintro ⟨G, hGcd, ⟨M, hGb⟩, ⟨x, y, hxy⟩, hdec⟩
  have hGc : Continuous G := hGcd.continuous
  have hdec' : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, operatorNorm G R ≤ ε := fun ε hε => by
    obtain ⟨R₀, _, hB⟩ := hdec ε hε
    filter_upwards [eventually_ge_atTop R₀] with R hR
    exact csInf_le ⟨0, fun _ h => h.1⟩ (hB R hR)
  have heq0 : ∀ w : ℝ, G w = G 0 := fun w => by
    by_cases hw : w = 0
    · rw [hw]
    · have htw : ∀ t : ℝ, 0 < t → t < 1 → G (t * w) = G w := fun t ht0 ht1 => by
        by_contra hne
        set δ : ℝ := ‖G (t * w) - G w‖
        have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        set α : ℝ := Real.sqrt (t⁻¹ - 1)
        have ht_inv : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
        have hα : 0 < α := Real.sqrt_pos.mpr (sub_pos.mpr ht_inv)
        have hz : (1 + α ^ 2) * (t * w) = w := by
          dsimp only [α]; rw [Real.sq_sqrt (sub_pos.mpr ht_inv).le, add_sub_cancel,
            ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
        have hlb := (wavepacket_lower_bound hGc hGb (mul_ne_zero ht0.ne' hw) hα).1
          (Real.pi * δ / 2) (by positivity)
        have hub := hdec' (Real.pi * δ / 2) (by positivity)
        obtain ⟨R, h1, h2⟩ := (hlb.and hub).exists
        rw [hz] at h1
        linarith [mul_pos Real.pi_pos hδ]
      have hseq : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      have ht1 : Tendsto (fun k : ℕ => G ((1 / ((k : ℝ) + 2)) * w)) atTop (nhds (G 0)) := by
        have h0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 2)) * w) atTop (nhds 0) := by
          simpa using hseq.mul_const w
        exact (hGc.tendsto 0).comp h0
      have ht2 : Tendsto (fun k : ℕ => G ((1 / ((k : ℝ) + 2)) * w)) atTop (nhds (G w)) :=
        tendsto_const_nhds.congr fun k =>
          (htw _ (by positivity) (div_lt_one (by positivity) |>.mpr (by linarith))).symm
      exact tendsto_nhds_unique ht2 ht1
  exact hxy ((heq0 x).trans (heq0 y).symm)

end

end Mathoverflow481206

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481206.main) :=
  Mathoverflow481206.not_main
