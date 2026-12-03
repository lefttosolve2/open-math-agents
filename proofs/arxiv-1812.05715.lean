/-
Refutes the merged formal statement using its closed-curve branch.
For the unit circle centered at 2i, the off-curve point 2i lies inside the
circle. The mean-value property and Jensen's inequality give
`optimalValue curve center ε ≤ ε` for every ε≥0. Consequently its
logarithmic error ratio cannot tend to an exponent strictly between0and1.

This identifies a range issue in the merged statement: it expressly permits
closed loops and tests every point away from the curve, including its
interior. The source's exterior extrapolation question remains unaddressed.
No new theorem about the intended open-arc problem is claimed.

The explicit circle witness, supremum bound, and logarithmic contradiction
are our argument. No external proof of this target was copied. The proof
uses Mathlib's classical mean-value theorem and Jensen inequality by name;
no external Lean theorem bodies are pasted.

Credits:

- @romechenko, canonical statement and definitions, commit0f16656060,
  `statements/arxiv-1812.05715.lean`.
- Yury Grabovsky and Narek Hovsepyan, *Optimal error estimates for analytic
  continuation in the upper half-plane*, Communications on Pure and Applied
  Mathematics74(2021)140–171, DOI10.1002/cpa.21901 (refereed),
  https://arxiv.org/abs/1812.05715v3 , Section2 and equation2.7.
- Mathlib's `Analysis.Complex.MeanValue` and `Analysis.Convex.Integral`
  supply the standard analytic ingredients (Apache-2.0 library).

-/
import OMAStatements.S_arxiv_1812_05715
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace AnalyticCircle001
open Set Filter MeasureTheory Complex
open scoped Topology

def center : ℂ := 2 * I
noncomputable def curve (t : ℝ) : ℂ := circleMap center 1 (2 * Real.pi * t)

theorem curve_contDiff : ContDiff ℝ 1 curve := by
  exact (contDiff_circleMap center 1).comp (contDiff_const.mul contDiff_id)

theorem curve_hasDeriv (t : ℝ) :
    HasDerivAt curve ((2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * t) * I)) t := by
  have hLin : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact (hasDerivAt_circleMap center 1 (2 * Real.pi * t)).scomp t hLin

theorem curve_deriv_norm (t : ℝ) : ‖deriv curve t‖ = 2 * Real.pi := by
  rw [(curve_hasDeriv t).deriv]
  simp [norm_smul,norm_mul,norm_circleMap_zero,abs_of_pos Real.pi_pos]

theorem curve_closed : curve 0 = curve 1 := by
  have hh := periodic_circleMap center 1 0
  simpa [curve] using hh.symm

theorem curve_injective : InjOn curve (Ico 0 1) := by
  intro x hx y hy hxy
  apply mul_left_cancel₀ (ne_of_gt Real.two_pi_pos)
  apply eq_of_circleMap_eq (by norm_num : (1 : ℝ) ≠ 0) _ hxy
  rw [abs_lt]
  constructor <;> nlinarith [Real.pi_pos,hx.1,hx.2,hy.1,hy.2]

theorem curve_in_halfplane (t : ℝ) : 0 < (curve t).im := by
  have hn : ‖curve t-center‖ = 1 := by simp [curve,circleMap_sub_center,norm_circleMap_zero]
  have hi : |(curve t-center).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq hn
  have hh := (abs_le.mp hi).1
  simp [center] at hh
  linarith

theorem center_off_curve : center ∉ curve '' Icc 0 1 := by
  rintro ⟨t,ht,he⟩
  exact circleMap_ne_center (by norm_num : (1 : ℝ) ≠ 0) he

theorem no_mid_exponent (g : ℝ → ℝ) (C : ℝ) (hC : 0 < C)
    (hNonneg : ∀ ε, 0 < ε → 0 ≤ g ε) (hBound : ∀ ε, 0 < ε → g ε ≤ C*ε) :
    ¬ ∃ a ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun ε : ℝ => Real.log (g ε)/Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  rintro ⟨a,ha,hLim⟩
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < Real.log (g ε)/Real.log ε :=
    (tendsto_order.mp hLim).1 0 ha.1
  have hEps0 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hEps1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hLowerLim : Tendsto (fun ε : ℝ => 1+Real.log C/Real.log ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log C))
  have hCompare : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      1+Real.log C/Real.log ε ≤ Real.log (g ε)/Real.log ε := by
    filter_upwards [hPos,hEps0,hEps1] with ε hRat hε0 hε1
    have hgNe : g ε ≠ 0 := by intro he; simp [he] at hRat
    have hgPos : 0 < g ε := lt_of_le_of_ne (hNonneg ε hε0) hgNe.symm
    have hLogNeg : Real.log ε < 0 := Real.log_neg hε0 hε1
    have hLog := Real.log_le_log hgPos (hBound ε hε0)
    rw [Real.log_mul (ne_of_gt hC) (ne_of_gt hε0)] at hLog
    have hh := div_le_div_of_nonpos_of_le hLogNeg.le hLog
    rw [add_div,div_self (ne_of_lt hLogNeg)] at hh
    simpa only [add_comm] using hh
  have hOne : (1 : ℝ) ≤ a := le_of_tendsto_of_tendsto hLowerLim hLim hCompare
  exact (not_le_of_gt ha.2) hOne

end AnalyticCircle001

namespace AnalyticCircle001
open Set Filter MeasureTheory Complex Metric Real
open scoped Topology

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

instance unitMeasure_probability : IsProbabilityMeasure unitMeasure where
  measure_univ := by simp [unitMeasure]

theorem norm_integral_square {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (F : α → ℂ) (hF : Integrable F μ)
    (hF2 : Integrable (fun t => ‖F t‖^2) μ) :
    ‖∫ t, F t ∂μ‖^2 ≤ ∫ t, ‖F t‖^2 ∂μ := by
  have hConv : ConvexOn ℝ (univ : Set ℂ) (fun z : ℂ => ‖z‖^2) :=
    convexOn_univ_norm.pow (fun z _ => norm_nonneg z) 2
  exact hConv.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (Eventually.of_forall (fun _ => mem_univ _)) hF hF2

theorem disk_in_halfplane {z : ℂ} (hz : z ∈ closedBall center 1) : 0 < z.im := by
  have hn : ‖z-center‖ ≤ 1 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hi := (Complex.abs_im_le_norm (z-center)).trans hn
  have hh := (abs_le.mp hi).1
  simp [center] at hh
  linarith

theorem mean_value_unit (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f {z | 0 < z.im}) :
    (∫ t, f (curve t) ∂unitMeasure) = f center := by
  have hCont : ContinuousOn f (closedBall center 1) :=
    hf.continuousOn.mono (fun _ hz => disk_in_halfplane hz)
  have hMean : circleAverage f center 1 = f center := by
    apply circleAverage_of_differentiable_on_off_countable (s := (∅ : Set ℂ)) countable_empty
    · simpa only [abs_one] using hCont
    · intro z hz
      apply (hf z (disk_in_halfplane (ball_subset_closedBall (by simpa only [abs_one] using hz.1)))).differentiableAt
      exact isOpen_lt continuous_const continuous_im |>.mem_nhds (disk_in_halfplane (ball_subset_closedBall (by simpa only [abs_one] using hz.1)))
  change (∫ t in Icc (0 : ℝ) 1, f (curve t)) = f center
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    (∫ t in (0 : ℝ)..1, f (curve t)) =
        (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap center 1 θ) := by
      simpa only [curve,mul_zero,mul_one] using
        intervalIntegral.integral_comp_mul_left (fun θ => f (circleMap center 1 θ))
          (a := 0) (b := 1) (ne_of_gt Real.two_pi_pos)
    _ = f center := hMean

theorem circle_value_bound (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f {z | 0 < z.im})
    (ε : ℝ) (hε : 0 ≤ ε)
    (hBound : (∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (‖f (curve t)‖^2 * ‖deriv curve t‖)) ≤ ENNReal.ofReal (ε^2)) :
    ‖f center‖ ≤ ε := by
  have hCont : ContinuousOn (fun t => f (curve t)) (Icc 0 1) :=
    hf.continuousOn.comp curve_contDiff.continuous.continuousOn (fun t _ => curve_in_halfplane t)
  have hF : Integrable (fun t => f (curve t)) unitMeasure := hCont.integrableOn_Icc
  have hF2 : Integrable (fun t => ‖f (curve t)‖^2) unitMeasure := (hCont.norm.pow 2).integrableOn_Icc
  have hWeighted : Integrable (fun t => ‖f (curve t)‖^2 * (2 * Real.pi)) unitMeasure := hF2.mul_const _
  have hWNonneg : 0 ≤ᵐ[unitMeasure] (fun t => ‖f (curve t)‖^2 * (2 * Real.pi)) :=
    Eventually.of_forall (fun _ => mul_nonneg (sq_nonneg _) Real.two_pi_pos.le)
  simp_rw [curve_deriv_norm] at hBound
  change (∫⁻ t, ENNReal.ofReal (‖f (curve t)‖^2 * (2 * Real.pi)) ∂unitMeasure) ≤ ENNReal.ofReal (ε^2) at hBound
  rw [← ofReal_integral_eq_lintegral_ofReal hWeighted hWNonneg] at hBound
  have hWR : (∫ t, ‖f (curve t)‖^2 * (2 * Real.pi) ∂unitMeasure) ≤ ε^2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp hBound
  rw [integral_mul_const] at hWR
  have hJ := norm_integral_square unitMeasure (fun t => f (curve t)) hF hF2
  rw [mean_value_unit f hf] at hJ
  have hIntPos : 0 ≤ ∫ t, ‖f (curve t)‖^2 ∂unitMeasure := integral_nonneg (fun _ => sq_nonneg _)
  have hPi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [norm_nonneg (f center)]

end AnalyticCircle001

namespace AnalyticCircle001
open Set Filter MeasureTheory Complex
open scoped Topology
open OMA.S_arxiv_1812_05715

theorem curve_good : IsInteriorCurve curve := by
  refine ⟨curve_contDiff.contDiffOn,Or.inr ⟨curve_closed,curve_injective⟩,?_,?_⟩
  · intro t ht
    exact curve_in_halfplane t
  · intro t ht hZero
    have hh := curve_deriv_norm t
    rw [hZero,norm_zero] at hh
    exact (ne_of_gt Real.two_pi_pos) hh.symm

theorem zero_hardy : InHardyUnitBall (fun _ : ℂ => 0) := by
  constructor
  · exact differentiableOn_const 0
  · intro y hy
    simp

theorem zero_feasible (ε : ℝ) : ∃ f : ℂ → ℂ,
    InHardyUnitBall f ∧ curveNormSq curve f ≤ ENNReal.ofReal (ε^2) ∧ (0 : ℝ) = ‖f center‖ := by
  refine ⟨fun _ => 0,zero_hardy,?_,by simp⟩
  simp [curveNormSq]

theorem optimal_le (ε : ℝ) (hε : 0 ≤ ε) : optimalValue curve center ε ≤ ε := by
  unfold optimalValue
  apply csSup_le
  · exact ⟨0,zero_feasible ε⟩
  · rintro r ⟨f,hHardy,hCurve,rfl⟩
    exact circle_value_bound f hHardy.1 ε hε hCurve

theorem optimal_nonneg (ε : ℝ) (hε : 0 ≤ ε) : 0 ≤ optimalValue curve center ε := by
  unfold optimalValue
  apply le_csSup
  · refine ⟨ε,?_⟩
    rintro r ⟨f,hHardy,hCurve,rfl⟩
    exact circle_value_bound f hHardy.1 ε hε hCurve
  · exact zero_feasible ε

theorem root_disproof : ¬ (
    ∀ (γ : ℝ → ℂ), IsInteriorCurve γ →
      ∀ z ∈ upperHalfPlane, z ∉ γ '' Icc 0 1 →
        ∃ a ∈ Ioo (0 : ℝ) 1,
          Tendsto (fun ε : ℝ => Real.log (optimalValue γ z ε) / Real.log ε)
            (𝓝[>] (0 : ℝ)) (𝓝 a)) := by
  intro h
  have hCenter : center ∈ upperHalfPlane := by simp [upperHalfPlane,center]
  have hLimit := h curve curve_good center hCenter center_off_curve
  apply no_mid_exponent (fun ε => optimalValue curve center ε) 1 (by norm_num) _ _ hLimit
  · intro ε hε
    exact optimal_nonneg ε hε.le
  · intro ε hε
    simpa only [one_mul] using optimal_le ε hε.le

end AnalyticCircle001

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_05715.main) :=
  AnalyticCircle001.root_disproof
