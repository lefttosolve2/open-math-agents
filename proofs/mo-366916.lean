import OMAStatements.S_mo_366916
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Relative Hilbert scheme of two points for a higher-dimensional Lefschetz fibration

For every complex dimension `d ≥ 3`, every Hausdorff `d`-dimensional complex manifold `E`, and every
holomorphic Lefschetz fibration `π : E → ℂ` with singular fiber over `0`, we construct a Hausdorff
`(2d - 1)`-dimensional complex manifold structure on the relative Hilbert scheme (Douady space)
`Hilb2Rel d E π` representing the Douady/Hilbert functor of length-`2` fiber subspaces
(`IsHolomorphicFamily`), and prove that the induced projection `hilbProj : Hilb2Rel d E π → ℂ` is a
holomorphic Morse-Bott ordinary-double-point degeneration of transverse rank `d` over `0` (with
local biholomorphic normal form `q ↦ ∑_{i < d} (q i) ^ 2` around every critical point, extending
Donaldson-Smith from `d = 2` to all `d ≥ 3`).
-/

namespace Mathoverflow366916

open scoped ContDiff Manifold Topology
open Set Filter Metric Complex OMA.S_mo_366916

/-! ### 1.1 Multivariable holomorphicity implies `ContDiffOn ℂ ∞` -/

lemma differentiableAt_intervalIntegral {m : ℕ} {x₀ : CSpace m} {ε : ℝ} (hε : 0 < ε)
    {G : CSpace m → ℝ → ℂ} {B : ℝ}
    (hcont : ∀ x ∈ ball x₀ ε, ContinuousOn (G x) (uIcc 0 (2 * Real.pi)))
    (hdiff : ∀ x ∈ ball x₀ ε, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      DifferentiableAt ℂ (fun y => G y θ) x)
    (hbnd : ∀ x ∈ ball x₀ ε, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖fderiv ℂ (fun y => G y θ) x‖ ≤ B) :
    DifferentiableAt ℂ (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), G x θ) x₀ := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have h0in : x₀ ∈ ball x₀ ε := mem_ball_self hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let μ := MeasureTheory.volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))
  have h1 : ∀ᶠ x in 𝓝 x₀, MeasureTheory.AEStronglyMeasurable (G x) μ := by
    filter_upwards [ball_mem_nhds x₀ hε] with x hx
    exact ((hcont x hx).aestronglyMeasurable measurableSet_uIcc).mono_measure
      (MeasureTheory.Measure.restrict_mono uIoc_subset_uIcc le_rfl)
  have h2 : IntervalIntegrable (G x₀) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hcont x₀ h0in).intervalIntegrable
  have h3 : MeasureTheory.AEStronglyMeasurable
      (fun θ => fderiv ℂ (fun y => G y θ) x₀) μ := by
    have hstep_ne : ∀ k : ℕ, ((δ : ℂ) / ((k : ℂ) + 1)) ≠ 0 := fun k =>
      div_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne') (by exact_mod_cast Nat.succ_ne_zero k)
    have hstep_norm : ∀ k : ℕ, ‖((δ : ℂ) / ((k : ℂ) + 1))‖ = δ / ((k : ℝ) + 1) := fun k => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le,
        show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) from by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have heq : ∀ i : Fin m, MeasureTheory.AEStronglyMeasurable
        (fun t => fderiv ℂ (fun y => G y t) x₀ (Pi.single i 1)) μ := by
      intro i
      let ei : CSpace m := Pi.single i 1
      let fk : ℕ → ℝ → ℂ := fun k t => ((δ : ℂ) / ((k : ℂ) + 1))⁻¹ *
        (G (x₀ + ((δ : ℂ) / ((k : ℂ) + 1)) • ei) t - G x₀ t)
      have hmeas_k : ∀ k : ℕ, MeasureTheory.AEStronglyMeasurable (fk k) μ := by
        intro k
        have hxk : x₀ + ((δ : ℂ) / ((k : ℂ) + 1)) • ei ∈ ball x₀ ε := by
          rw [mem_ball, dist_self_add_left, norm_smul, hstep_norm]
          have hei : ‖ei‖ ≤ 1 := by simp [ei, Pi.norm_single]
          have hden : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hq : δ / ((k : ℝ) + 1) ≤ δ := by
            simpa using div_le_div_of_nonneg_left hδ.le zero_lt_one hden
          calc (δ / ((k : ℝ) + 1)) * ‖ei‖ ≤ δ * 1 :=
                mul_le_mul hq hei (norm_nonneg _) hδ.le
            _ < ε := by simp only [δ]; linarith
        exact ((continuousOn_const.mul ((hcont _ hxk).sub (hcont x₀ h0in))).aestronglyMeasurable
          measurableSet_uIcc).mono_measure
          (MeasureTheory.Measure.restrict_mono uIoc_subset_uIcc le_rfl)
      refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_k ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with θ hθ
      have hθ' : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := uIcc_of_le hpi ▸ uIoc_subset_uIcc hθ
      have hbase : HasFDerivAt (fun y => G y θ) (fderiv ℂ (fun y => G y θ) x₀)
          (x₀ + (0 : ℂ) • ei) := by
        simpa using (hdiff x₀ h0in θ hθ').hasFDerivAt
      have hd : HasDerivAt (fun z : ℂ => G (x₀ + z • ei) θ)
          (fderiv ℂ (fun y => G y θ) x₀ ei) 0 := by
        have hh := hbase.comp_hasDerivAt (0 : ℂ) (((hasDerivAt_id (0 : ℂ)).smul_const ei).const_add x₀); rw [one_smul] at hh; exact hh
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have hseq : Tendsto (fun k : ℕ => ((δ : ℂ) / ((k : ℂ) + 1))) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_, Eventually.of_forall hstep_ne⟩
        simp_rw [hstep_norm]
        exact tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine (Filter.Tendsto.comp hd hseq).congr fun k => ?_
      simp [fk, Function.comp, slope_def_field, div_eq_inv_mul]
    have hsum : MeasureTheory.AEStronglyMeasurable (fun θ : ℝ =>
        ∑ i : Fin m, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).smulRight
          (fderiv ℂ (fun y => G y θ) x₀ (Pi.single i 1))) μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        (ContinuousLinearMap.smulRightL ℂ (CSpace m) ℂ
          (ContinuousLinearMap.proj i)).continuous.comp_aestronglyMeasurable (heq i)
    refine hsum.congr (Eventually.of_forall fun θ => ?_)
    ext v
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hv : v = ∑ i : Fin m, v i • (Pi.single i (1 : ℂ) : CSpace m) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [hv]
    simp [map_sum, map_smul, smul_eq_mul]
  have h4 : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ uIoc 0 (2 * Real.pi) →
      ∀ x ∈ ball x₀ ε, ‖fderiv ℂ (fun y => G y θ) x‖ ≤ B :=
    Eventually.of_forall fun θ hθ x hx =>
      hbnd x hx θ (uIcc_of_le hpi ▸ uIoc_subset_uIcc hθ)
  have h5 : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ uIoc 0 (2 * Real.pi) →
      ∀ x ∈ ball x₀ ε, HasFDerivAt (fun y => G y θ) (fderiv ℂ (fun y => G y θ) x) x :=
    Eventually.of_forall fun θ hθ x hx =>
      (hdiff x hx θ (uIcc_of_le hpi ▸ uIoc_subset_uIcc hθ)).hasFDerivAt
  exact (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (ball_mem_nhds x₀ hε) h1 h2 h3 h4 intervalIntegrable_const h5).differentiableAt

lemma norm_fderiv_le_of_bound {m : ℕ} {x : CSpace m} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {f : CSpace m → ℂ} (hf : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2 * M / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (mul_nonneg zero_le_two hM) hr.le)
    fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set ρ : ℝ := r / (2 * ‖v‖)
  have hρ : 0 < ρ := div_pos hr (mul_pos zero_lt_two hvn)
  have hsub : ∀ ζ ∈ ball (0 : ℂ) (2 * ρ), x + ζ • v ∈ ball x r := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ball, dist_self_add_left, norm_smul]
    calc ‖ζ‖ * ‖v‖ < (2 * ρ) * ‖v‖ := mul_lt_mul_of_pos_right hζ hvn
      _ = r := by have := hvn.ne'; simp only [ρ]; field_simp
  have hg : DifferentiableOn ℂ (fun ζ : ℂ => f (x + ζ • v)) (ball 0 (2 * ρ)) := fun ζ hζ =>
    (((hf _ (hsub ζ hζ)).differentiableAt (isOpen_ball.mem_nhds (hsub ζ hζ))).comp ζ
      ((differentiableAt_id.smul_const v).const_add x)).differentiableWithinAt
  have hder : HasDerivAt (fun ζ : ℂ => f (x + ζ • v)) (fderiv ℂ f x v) 0 := by
    have h0 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
      simpa using ((hf x (mem_ball_self hr)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hr))).hasFDerivAt
    have hh := h0.comp_hasDerivAt (0 : ℂ) (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x); rw [one_smul] at hh; exact hh
  have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    isOpen_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ)) hg (mem_ball_self hρ)
  rw [hder.deriv] at hcauchy
  rw [← hcauchy, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have h1 : ‖∮ ζ in C((0 : ℂ), ρ), ((ζ - 0) ^ 2)⁻¹ • f (x + ζ • v)‖ ≤
      2 * Real.pi * ρ * (M / ρ ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le fun ζ hζ => ?_
    rw [mem_sphere_zero_iff_norm] at hζ
    have hζin : ζ ∈ ball (0 : ℂ) (2 * ρ) := by rw [mem_ball_zero_iff, hζ]; linarith
    simp only [sub_zero, smul_eq_mul, norm_mul, norm_inv, norm_pow, hζ, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (hsub ζ hζin)) (inv_nonneg.mpr (sq_nonneg ρ))
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hr0 : r ≠ 0 := hr.ne'
  have hv0 : ‖v‖ ≠ 0 := hvn.ne'
  calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C((0 : ℂ), ρ), ((ζ - 0) ^ 2)⁻¹ • f (x + ζ • v)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (M / ρ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = M / ρ := by field_simp
    _ = 2 * M / r * ‖v‖ := by simp only [ρ]; field_simp

lemma differentiableOn_fderiv_apply {m : ℕ} {U : Set (CSpace m)} (hU : IsOpen U)
    {f : CSpace m → ℂ} (hf : DifferentiableOn ℂ f U) (v : CSpace m) :
    DifferentiableOn ℂ (fun x => fderiv ℂ f x v) U := by
  by_cases hv : v = 0
  · simp [hv, differentiableOn_const]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  intro x₀ hx₀
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set r : ℝ := R / 4
  have hr : 0 < r := by positivity
  have hcb : closedBall x₀ (3 * r) ⊆ U := fun y hy =>
    hRU (lt_of_le_of_lt (mem_closedBall.mp hy) (by simp only [r]; linarith))
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (3 * r)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hcb)
  set M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hM' : ∀ y ∈ closedBall x₀ (3 * r), ‖f y‖ ≤ M' := fun y hy =>
    (hM y hy).trans (le_max_left _ _)
  set ρ : ℝ := r / (2 * ‖v‖)
  have hρ : 0 < ρ := div_pos hr (mul_pos zero_lt_two hvn)
  have hmem : ∀ x ∈ ball x₀ r, ∀ ζ : ℂ, ‖ζ‖ < 2 * ρ → x + ζ • v ∈ ball x₀ (2 * r) := by
    intro x hx ζ hζ
    rw [mem_ball] at hx ⊢
    calc dist (x + ζ • v) x₀ ≤ dist (x + ζ • v) x + dist x x₀ := dist_triangle _ _ _
      _ = ‖ζ‖ * ‖v‖ + dist x x₀ := by rw [dist_self_add_left, norm_smul]
      _ < (2 * ρ) * ‖v‖ + r := add_lt_add (mul_lt_mul_of_pos_right hζ hvn) hx
      _ = 2 * r := by have := hvn.ne'; simp only [ρ]; field_simp; ring
  have hdiff_pt : ∀ y ∈ ball x₀ (3 * r), DifferentiableAt ℂ f y := fun y hy =>
    (hf y (hcb (ball_subset_closedBall hy))).differentiableAt
      (hU.mem_nhds (hcb (ball_subset_closedBall hy)))
  have hfbnd : ∀ y ∈ ball x₀ (2 * r), ‖fderiv ℂ f y‖ ≤ 2 * M' / r := by
    intro y hy
    refine norm_fderiv_le_of_bound hr hM'0 (fun z hz => (hdiff_pt z ?_).differentiableWithinAt)
      (fun z hz => hM' z (ball_subset_closedBall ?_))
    all_goals
      rw [mem_ball] at hy hz ⊢
      linarith [dist_triangle z y x₀]
  let cθ : ℝ → ℂ := fun θ => deriv (circleMap 0 ρ) θ * ((circleMap 0 ρ θ) ^ 2)⁻¹
  have hcθ_cont : Continuous cθ := by
    have hd : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * Complex.I :=
      funext fun θ => deriv_circleMap 0 ρ θ
    refine Continuous.mul (hd ▸ (continuous_circleMap 0 ρ).mul continuous_const) ?_
    exact ((continuous_circleMap 0 ρ).pow 2).inv₀ fun θ =>
      pow_ne_zero 2 (circleMap_ne_center hρ.ne')
  have hrep : ∀ x ∈ ball x₀ r, fderiv ℂ f x v =
      (2 * ↑Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        cθ θ * f (x + circleMap 0 ρ θ • v) := by
    intro x hx
    have hg : DifferentiableOn ℂ (fun ζ : ℂ => f (x + ζ • v)) (ball 0 (2 * ρ)) := fun ζ hζ =>
      ((hdiff_pt _ (ball_subset_ball (by linarith) (hmem x hx ζ (mem_ball_zero_iff.mp hζ)))).comp ζ
        ((differentiableAt_id.smul_const v).const_add x)).differentiableWithinAt
    have hder : HasDerivAt (fun ζ : ℂ => f (x + ζ • v)) (fderiv ℂ f x v) 0 := by
      have hx0 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
        simpa using (hdiff_pt x (ball_subset_ball (by linarith) hx)).hasFDerivAt
      have hh := hx0.comp_hasDerivAt (0 : ℂ) (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x); rw [one_smul] at hh; exact hh
    have hc := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      isOpen_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ)) hg (mem_ball_self hρ)
    rw [hder.deriv] at hc
    rw [← hc, circleIntegral]
    simp [cθ, smul_eq_mul, mul_assoc]
  have hint_diff : DifferentiableAt ℂ (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      cθ θ * f (x + circleMap 0 ρ θ • v)) x₀ := by
    refine differentiableAt_intervalIntegral hr (B := (2 * M' / r) / ρ) ?_ ?_ ?_
    · intro x hx
      refine hcθ_cont.continuousOn.mul (hf.continuousOn.comp ?_ fun θ _ => ?_)
      · exact (continuous_const.add ((continuous_circleMap 0 ρ).smul continuous_const)).continuousOn
      · exact hcb (ball_subset_closedBall (ball_subset_ball (by linarith)
          (hmem x hx _ (by rw [norm_circleMap_zero, abs_of_pos hρ]; linarith))))
    · intro x hx θ _
      refine DifferentiableAt.const_mul ?_ (cθ θ)
      exact (hdiff_pt _ (ball_subset_ball (by linarith) (hmem x hx _ (by
        rw [norm_circleMap_zero, abs_of_pos hρ]; linarith)))).comp x
        (differentiableAt_id.add_const (circleMap 0 ρ θ • v))
    · intro x hx θ _
      have hcθn : ‖cθ θ‖ = ρ⁻¹ := by
        simp only [cθ, deriv_circleMap, norm_mul, norm_inv, norm_pow, norm_circleMap_zero,
          Complex.norm_I, mul_one, abs_of_pos hρ]
        have := hρ.ne'; field_simp
      have hy : x + circleMap 0 ρ θ • v ∈ ball x₀ (2 * r) :=
        hmem x hx _ (by rw [norm_circleMap_zero, abs_of_pos hρ]; linarith)
      have htr : HasFDerivAt (fun y : CSpace m => y + circleMap 0 ρ θ • v)
          (ContinuousLinearMap.id ℂ (CSpace m)) x :=
        (hasFDerivAt_id x).add_const (circleMap 0 ρ θ • v)
      have hfd : HasFDerivAt (fun y => cθ θ * f (y + circleMap 0 ρ θ • v))
          (cθ θ • fderiv ℂ f (x + circleMap 0 ρ θ • v)) x := by
        simpa using ((hdiff_pt _ (ball_subset_ball (by linarith) hy)).hasFDerivAt.comp x htr
          |>.const_mul (cθ θ))
      rw [hfd.fderiv, norm_smul, hcθn, div_eq_inv_mul (2 * M' / r) ρ]
      exact mul_le_mul_of_nonneg_left (hfbnd _ hy) (inv_nonneg.mpr hρ.le)
  have hmul : DifferentiableAt ℂ (fun x => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), cθ θ * f (x + circleMap 0 ρ θ • v)) x₀ :=
    hint_diff.const_mul _
  exact (hmul.congr_of_eventuallyEq
    (eventually_of_mem (ball_mem_nhds x₀ hr) hrep)).differentiableWithinAt

theorem hol_contDiffOn {m : ℕ} {U : Set (CSpace m)} (hU : IsOpen U)
    {f : CSpace m → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ∞ f U := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ k ih =>
    change ContDiffOn ℂ (((k : ℕ∞) : ℕ∞ω) + 1) f U
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hf, by simp, ?_⟩
    have hlin : fderiv ℂ f = fun x =>
        ∑ i : Fin m, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).smulRight
          (fderiv ℂ f x (Pi.single i 1)) := by
      ext x v
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hv : v = ∑ i : Fin m, v i • (Pi.single i (1 : ℂ) : CSpace m) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hlin]
    refine ContDiffOn.sum fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (CSpace m) ℂ
      (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn
      (ih (differentiableOn_fderiv_apply hU hf (Pi.single i 1)))

theorem hol_contDiffOn_pi {m n : ℕ} {U : Set (CSpace m)} (hU : IsOpen U)
    {F : CSpace m → CSpace n} (hF : DifferentiableOn ℂ F U) :
    ContDiffOn ℂ ∞ F U :=
  contDiffOn_pi.mpr fun i =>
    hol_contDiffOn hU fun x hx =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).differentiableAt
        |>.comp_differentiableWithinAt x (hF x hx)

/-! ### 1.2 Holomorphic local square root and Cauchy even-quotient decomposition -/

lemma exists_hol_sqrt {z₀ w₀ : ℂ} (hz₀ : z₀ ≠ 0) (hw₀ : w₀ ^ 2 = z₀) :
    ∃ (r : ℝ) (sq : ℂ → ℂ), 0 < r ∧ DifferentiableOn ℂ sq (ball z₀ r) ∧
      sq z₀ = w₀ ∧ ∀ z ∈ ball z₀ r, sq z ^ 2 = z ∧ sq z ≠ 0 := by
  have hr : 0 < ‖z₀‖ / 2 := half_pos (norm_pos_iff.mpr hz₀)
  let sq : ℂ → ℂ := fun z => w₀ * Complex.exp (Complex.log (z / z₀) / 2)
  refine ⟨‖z₀‖ / 2, sq, hr, ?_, ?_, ?_⟩
  · have hslit : ∀ z ∈ ball z₀ (‖z₀‖ / 2), z / z₀ ∈ Complex.slitPlane := by
      intro z hz
      rw [Complex.mem_slitPlane_iff]
      left
      have hd : ‖z / z₀ - 1‖ < 1 / 2 := by
        have h1 : z / z₀ - 1 = (z - z₀) / z₀ := by field_simp
        rw [h1, norm_div]
        rw [mem_ball, dist_eq_norm] at hz
        rw [div_lt_div_iff₀ (norm_pos_iff.mpr hz₀) zero_lt_two]
        linarith
      have hre : -(1 / 2 : ℝ) < (z / z₀ - 1).re := by
        have := neg_abs_le (z / z₀ - 1).re
        have := (Complex.abs_re_le_norm (z / z₀ - 1)).trans_lt hd
        linarith
      simp only [Complex.sub_re, Complex.one_re] at hre
      linarith
    intro z hz
    refine (DifferentiableAt.const_mul ?_ w₀).differentiableWithinAt
    exact Complex.differentiableAt_exp.comp z
      (((Complex.differentiableAt_log (hslit z hz)).comp z
        (differentiableAt_id.div_const z₀)).div_const 2)
  · simp [sq, div_self hz₀]
  · intro z hz
    have hzne : z ≠ 0 := by
      rintro rfl
      rw [mem_ball, dist_zero_left] at hz
      linarith [norm_pos_iff.mpr hz₀]
    have hsq : sq z ^ 2 = z := by
      simp only [sq, mul_pow, hw₀, ← Complex.exp_nat_mul]
      rw [show (2 : ℕ) * (Complex.log (z / z₀) / 2) = Complex.log (z / z₀) from by ring,
        Complex.exp_log (div_ne_zero hzne hz₀), mul_div_cancel₀ _ hz₀]
    exact ⟨hsq, fun h0 => hzne (by rw [← hsq, h0, zero_pow two_ne_zero])⟩

private lemma cauchy_integral_param_hol {m d : ℕ} {V : Set (CSpace d)} (hV : IsOpen V)
    {F : CSpace d → ℂ} (hF : DifferentiableOn ℂ F V)
    {S₁ : Set (CSpace m)} (hS₁ : IsOpen S₁)
    {c u : CSpace m → CSpace d} {σ : CSpace m → ℂ}
    (hc : DifferentiableOn ℂ c S₁) (hu : DifferentiableOn ℂ u S₁) (hσ : DifferentiableOn ℂ σ S₁)
    {ρ : ℝ}
    (hpt : ∀ s ∈ S₁, ∀ θ : ℝ, c s + circleMap 0 ρ θ • u s ∈ V)
    (hden : ∀ s ∈ S₁, ∀ θ : ℝ, (circleMap 0 ρ θ) ^ 2 - σ s ≠ 0)
    (φ : ℂ → ℂ) (hφ : Continuous φ) :
    DifferentiableOn ℂ (fun s => (2 * ↑Real.pi * Complex.I)⁻¹ *
      ∮ ζ in C((0 : ℂ), ρ), φ ζ * F (c s + ζ • u s) / (ζ ^ 2 - σ s)) S₁ := by
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by decide
  have hfc : ContinuousOn (fderiv ℂ c) S₁ :=
    (hol_contDiffOn_pi hS₁ hc).continuousOn_fderiv_of_isOpen hS₁ h1inf
  have hfu : ContinuousOn (fderiv ℂ u) S₁ :=
    (hol_contDiffOn_pi hS₁ hu).continuousOn_fderiv_of_isOpen hS₁ h1inf
  have hfσ : ContinuousOn (fderiv ℂ σ) S₁ :=
    (hol_contDiffOn hS₁ hσ).continuousOn_fderiv_of_isOpen hS₁ h1inf
  have hfF : ContinuousOn (fderiv ℂ F) V :=
    (hol_contDiffOn hV hF).continuousOn_fderiv_of_isOpen hV h1inf
  have hdcirc : Continuous (deriv (circleMap 0 ρ)) := by
    have : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * Complex.I :=
      funext fun θ => deriv_circleMap 0 ρ θ
    exact this ▸ (continuous_circleMap 0 ρ).mul continuous_const
  let G : CSpace m → ℝ → ℂ := fun s θ =>
    deriv (circleMap 0 ρ) θ *
      (φ (circleMap 0 ρ θ) * F (c s + circleMap 0 ρ θ • u s) /
        ((circleMap 0 ρ θ) ^ 2 - σ s))
  let G' : CSpace m → ℝ → CSpace m →L[ℂ] ℂ := fun s θ =>
    (deriv (circleMap 0 ρ) θ / ((circleMap 0 ρ θ) ^ 2 - σ s) ^ 2) •
      (((circleMap 0 ρ θ) ^ 2 - σ s) •
        (φ (circleMap 0 ρ θ) • ((fderiv ℂ F (c s + circleMap 0 ρ θ • u s)).comp
          (fderiv ℂ c s + circleMap 0 ρ θ • fderiv ℂ u s))) +
        (φ (circleMap 0 ρ θ) * F (c s + circleMap 0 ρ θ • u s)) • fderiv ℂ σ s)
  have hGdiff : ∀ s ∈ S₁, ∀ θ : ℝ, HasFDerivAt (fun y => G y θ) (G' s θ) s := by
    intro s hs θ
    have hzV : c s + circleMap 0 ρ θ • u s ∈ V := hpt s hs θ
    have h1 : HasFDerivAt (fun y => c y + circleMap 0 ρ θ • u y)
        (fderiv ℂ c s + circleMap 0 ρ θ • fderiv ℂ u s) s := by
      exact ((hc s hs).differentiableAt (hS₁.mem_nhds hs)).hasFDerivAt.add
        (((hu s hs).differentiableAt (hS₁.mem_nhds hs)).hasFDerivAt.const_smul (circleMap 0 ρ θ))
    have h2 : HasFDerivAt (fun y => φ (circleMap 0 ρ θ) * F (c y + circleMap 0 ρ θ • u y))
        (φ (circleMap 0 ρ θ) • ((fderiv ℂ F (c s + circleMap 0 ρ θ • u s)).comp
          (fderiv ℂ c s + circleMap 0 ρ θ • fderiv ℂ u s))) s :=
      (((hF _ hzV).differentiableAt (hV.mem_nhds hzV)).hasFDerivAt.comp s h1).const_mul _
    have h3 : HasFDerivAt (fun y => (circleMap 0 ρ θ) ^ 2 - σ y) (-fderiv ℂ σ s) s := by
      simpa using ((hσ s hs).differentiableAt (hS₁.mem_nhds hs)).hasFDerivAt.const_sub
        ((circleMap 0 ρ θ) ^ 2)
    have h3i := (hasDerivAt_inv (hden s hs θ)).comp_hasFDerivAt s h3
    have h23 := (h2.mul h3i).const_mul (deriv (circleMap 0 ρ) θ)
    change HasFDerivAt (fun y => G y θ) _ s at h23
    refine h23.congr_fderiv ?_
    ext v
    simp only [G', Function.comp_apply, smul_apply, add_apply, neg_apply, smul_eq_mul]
    have hd0 := hden s hs θ; field_simp [hd0]; ring
  have hG'_cont : ContinuousOn (fun p : CSpace m × ℝ => ‖G' p.1 p.2‖) (S₁ ×ˢ univ) := by
    have hZ : ContinuousOn (fun p : CSpace m × ℝ => c p.1 + circleMap 0 ρ p.2 • u p.1)
        (S₁ ×ˢ univ) :=
      (hc.continuousOn.comp continuousOn_fst fun p hp => hp.1).add
        (((continuous_circleMap 0 ρ).comp continuous_snd).continuousOn.smul
          (hu.continuousOn.comp continuousOn_fst fun p hp => hp.1))
    have hZV : MapsTo (fun p : CSpace m × ℝ => c p.1 + circleMap 0 ρ p.2 • u p.1)
        (S₁ ×ˢ univ) V := fun p hp => hpt p.1 hp.1 p.2
    have hD : ContinuousOn (fun p : CSpace m × ℝ => (circleMap 0 ρ p.2) ^ 2 - σ p.1)
        (S₁ ×ˢ univ) :=
      (((continuous_circleMap 0 ρ).pow 2).comp continuous_snd).continuousOn.sub
        (hσ.continuousOn.comp continuousOn_fst fun p hp => hp.1)
    have hPhi : ContinuousOn (fun p : CSpace m × ℝ => φ (circleMap 0 ρ p.2)) (S₁ ×ˢ univ) :=
      ((hφ.comp (continuous_circleMap 0 ρ)).comp continuous_snd).continuousOn
    have hComp : ContinuousOn (fun p : CSpace m × ℝ =>
        (fderiv ℂ F (c p.1 + circleMap 0 ρ p.2 • u p.1)).comp
          (fderiv ℂ c p.1 + circleMap 0 ρ p.2 • fderiv ℂ u p.1)) (S₁ ×ˢ univ) :=
      ContinuousOn.clm_comp (hfF.comp hZ hZV)
        ((hfc.comp continuousOn_fst fun p hp => hp.1).add
          (((continuous_circleMap 0 ρ).comp continuous_snd).continuousOn.smul
            (hfu.comp continuousOn_fst fun p hp => hp.1)))
    refine ContinuousOn.norm ?_
    refine (((hdcirc.comp continuous_snd).continuousOn.div (hD.pow 2)
      fun p hp => pow_ne_zero 2 (hden p.1 hp.1 p.2)).smul ?_)
    exact (hD.smul (hPhi.smul hComp)).add
      ((hPhi.mul (hF.continuousOn.comp hZ hZV)).smul
        (hfσ.comp continuousOn_fst fun p hp => hp.1))
  intro s₁ hs₁
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.mp hS₁ s₁ hs₁
  have hcb : closedBall s₁ (ε / 2) ⊆ S₁ := fun s hs =>
    hεS (lt_of_le_of_lt (mem_closedBall.mp hs) (half_lt_self hε))
  have hK : IsCompact (closedBall s₁ (ε / 2) ×ˢ uIcc (0 : ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall s₁ (ε / 2)).prod isCompact_uIcc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hG'_cont.mono fun p hp => ⟨hcb hp.1, trivial⟩)
  have hint : DifferentiableAt ℂ (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi), G s θ) s₁ := by
    refine differentiableAt_intervalIntegral (half_pos hε) (B := B) ?_ ?_ ?_
    · intro s hs
      have hs' := hcb (ball_subset_closedBall hs)
      refine hdcirc.continuousOn.mul (((hφ.comp (continuous_circleMap 0 ρ)).continuousOn.mul ?_).div
        (((continuous_circleMap 0 ρ).pow 2).continuousOn.sub continuousOn_const)
        fun θ _ => hden s hs' θ)
      exact hF.continuousOn.comp
        (continuous_const.add ((continuous_circleMap 0 ρ).smul continuous_const)).continuousOn
        fun θ _ => hpt s hs' θ
    · intro s hs θ _
      exact (hGdiff s (hcb (ball_subset_closedBall hs)) θ).differentiableAt
    · intro s hs θ hθ
      have hmem : (s, θ) ∈ closedBall s₁ (ε / 2) ×ˢ uIcc 0 (2 * Real.pi) :=
        ⟨ball_subset_closedBall hs, (uIcc_of_le Real.two_pi_pos.le).symm ▸ hθ⟩
      rw [(hGdiff s (hcb (ball_subset_closedBall hs)) θ).fderiv]
      exact (le_abs_self _).trans (by simpa using hB (s, θ) hmem)
  have hmul : DifferentiableAt ℂ (fun s => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), G s θ) s₁ := hint.const_mul _
  exact hmul.differentiableWithinAt

lemma cauchy_even_decomp {m d : ℕ} {V : Set (CSpace d)} (hV : IsOpen V)
    {F : CSpace d → ℂ} (hF : DifferentiableOn ℂ F V)
    {S : Set (CSpace m)} (hS : IsOpen S)
    {c u : CSpace m → CSpace d} {σ : CSpace m → ℂ}
    (hc : DifferentiableOn ℂ c S) (hu : DifferentiableOn ℂ u S) (hσ : DifferentiableOn ℂ σ S)
    {s₀ : CSpace m} (hs₀ : s₀ ∈ S) (hin : ∀ w : ℂ, w ^ 2 = σ s₀ → c s₀ + w • u s₀ ∈ V) :
    ∃ (S₁ : Set (CSpace m)) (A B : CSpace m → ℂ),
      IsOpen S₁ ∧ s₀ ∈ S₁ ∧ S₁ ⊆ S ∧
      DifferentiableOn ℂ A S₁ ∧ DifferentiableOn ℂ B S₁ ∧
      (∀ s ∈ S₁, ∀ w : ℂ, w ^ 2 = σ s →
        c s + w • u s ∈ V ∧ F (c s + w • u s) = A s + B s * w) ∧
      (∀ s ∈ S₁, σ s = 0 → A s = F (c s) ∧ B s = fderiv ℂ F (c s) (u s)) := by
  by_cases hσ0 : σ s₀ = 0
  · have hc0 : c s₀ ∈ V := by simpa using hin 0 (by simp [hσ0])
    obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV (c s₀) hc0
    set δ : ℝ := R / 2
    have hδ : 0 < δ := half_pos hR
    set M_u : ℝ := ‖u s₀‖ + 1
    have hMu : 0 < M_u := by positivity
    set ρ : ℝ := δ / (2 * M_u)
    have hρ : 0 < ρ := div_pos hδ (mul_pos zero_lt_two hMu)
    let S₁ : Set (CSpace m) :=
      ((S ∩ {s | ‖c s - c s₀‖ < δ}) ∩ (S ∩ {s | ‖u s‖ < M_u})) ∩
        (S ∩ {s | ‖σ s‖ < (ρ / 2) ^ 2})
    have hS₁_open : IsOpen S₁ :=
      ((hc.continuousOn.isOpen_inter_preimage hS
          (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)).inter
        (hu.continuousOn.isOpen_inter_preimage hS
          (isOpen_lt continuous_norm continuous_const))).inter
        (hσ.continuousOn.isOpen_inter_preimage hS
          (isOpen_lt continuous_norm continuous_const))
    have hs₀₁ : s₀ ∈ S₁ :=
      ⟨⟨⟨hs₀, by simp [hδ]⟩, ⟨hs₀, by simp [M_u]⟩⟩,
        ⟨hs₀, by simp [hσ0, sq_pos_of_pos (half_pos hρ)]⟩⟩
    have hS₁S : S₁ ⊆ S := fun s hs => hs.2.1
    have hsubV : ∀ s ∈ S₁, ∀ ζ : ℂ, ‖ζ‖ < 2 * ρ → c s + ζ • u s ∈ V := by
      intro s hs ζ hζ
      apply hRV
      rw [mem_ball, dist_eq_norm,
        show c s + ζ • u s - c s₀ = (c s - c s₀) + ζ • u s from by abel]
      have hcs : ‖c s - c s₀‖ < δ := hs.1.1.2
      have hus : ‖u s‖ < M_u := hs.1.2.2
      calc ‖(c s - c s₀) + ζ • u s‖ ≤ ‖c s - c s₀‖ + ‖ζ‖ * ‖u s‖ := by
            simpa [norm_smul] using norm_add_le (c s - c s₀) (ζ • u s)
        _ < δ + (2 * ρ) * M_u :=
            add_lt_add hcs (mul_lt_mul'' hζ hus (norm_nonneg _) (norm_nonneg _))
        _ = R := by have := hMu.ne'; simp only [ρ, δ]; field_simp; ring
    have hpt : ∀ s ∈ S₁, ∀ θ : ℝ, c s + circleMap 0 ρ θ • u s ∈ V := fun s hs θ =>
      hsubV s hs _ (by rw [norm_circleMap_zero, abs_of_pos hρ]; linarith)
    have hden_ne : ∀ s ∈ S₁, ∀ θ : ℝ, (circleMap 0 ρ θ) ^ 2 - σ s ≠ 0 := by
      intro s hs θ h0
      have hσs : ‖σ s‖ < (ρ / 2) ^ 2 := hs.2.2
      have h1 : ‖(circleMap 0 ρ θ) ^ 2‖ = ρ ^ 2 := by
        rw [norm_pow, norm_circleMap_zero, abs_of_pos hρ]
      rw [sub_eq_zero.mp h0] at h1
      nlinarith [sq_pos_of_pos hρ]
    let A : CSpace m → ℂ := fun s => (2 * ↑Real.pi * Complex.I)⁻¹ *
      ∮ ζ in C((0 : ℂ), ρ), id ζ * F (c s + ζ • u s) / (ζ ^ 2 - σ s)
    let B : CSpace m → ℂ := fun s => (2 * ↑Real.pi * Complex.I)⁻¹ *
      ∮ ζ in C((0 : ℂ), ρ), (1 : ℂ) * F (c s + ζ • u s) / (ζ ^ 2 - σ s)
    have hA : DifferentiableOn ℂ A S₁ :=
      cauchy_integral_param_hol hV hF hS₁_open (hc.mono hS₁S) (hu.mono hS₁S) (hσ.mono hS₁S)
        hpt hden_ne id continuous_id
    have hB : DifferentiableOn ℂ B S₁ :=
      cauchy_integral_param_hol hV hF hS₁_open (hc.mono hS₁S) (hu.mono hS₁S) (hσ.mono hS₁S)
        hpt hden_ne (fun _ => 1) continuous_const
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hg_diff : ∀ s ∈ S₁,
        DifferentiableOn ℂ (fun ζ : ℂ => F (c s + ζ • u s)) (ball 0 (2 * ρ)) :=
      fun s hs ζ hζ =>
        (((hF _ (hsubV s hs ζ (mem_ball_zero_iff.mp hζ))).differentiableAt
          (hV.mem_nhds (hsubV s hs ζ (mem_ball_zero_iff.mp hζ)))).comp ζ
          ((differentiableAt_id.smul_const (u s)).const_add (c s))).differentiableWithinAt
    have hcauchy_pt : ∀ s ∈ S₁, ∀ w ∈ ball (0 : ℂ) ρ,
        ∮ ζ in C((0 : ℂ), ρ), F (c s + ζ • u s) / (ζ - w) =
          2 * ↑Real.pi * Complex.I * F (c s + w • u s) := by
      intro s hs w hw
      have hgd := hg_diff s hs
      exact Complex.circleIntegral_div_sub_of_differentiable_on_off_countable countable_empty hw
        (hgd.continuousOn.mono (closedBall_subset_ball (by linarith)))
        fun ζ hζ => (hgd ζ (ball_subset_ball (by linarith) hζ.1)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hζ.1))
    have hA_zero : ∀ s ∈ S₁, σ s = 0 → A s = F (c s) := by
      intro s hs hσs
      have heq : ∮ ζ in C((0 : ℂ), ρ), id ζ * F (c s + ζ • u s) / (ζ ^ 2 - σ s) =
          ∮ ζ in C((0 : ℂ), ρ), F (c s + ζ • u s) / (ζ - 0) := by
        refine circleIntegral.integral_congr hρ.le fun ζ hζ => ?_
        have hζ0 : ζ ≠ 0 := by rintro rfl; rw [mem_sphere_zero_iff_norm, norm_zero] at hζ; linarith
        simp only [id, hσs, sub_zero]; field_simp
      change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * _ = F (c s)
      rw [heq, hcauchy_pt s hs 0 (mem_ball_self hρ), inv_mul_cancel_left₀ h2piI]
      simp
    refine ⟨S₁, A, B, hS₁_open, hs₀₁, hS₁S, hA, hB, ?_, ?_⟩
    · intro s hs w hw
      have hσs : ‖σ s‖ < (ρ / 2) ^ 2 := hs.2.2
      have hwn : ‖w‖ < ρ := by
        rw [← hw, norm_pow] at hσs
        nlinarith [norm_nonneg w, hρ]
      refine ⟨hsubV s hs w (by linarith), ?_⟩
      by_cases hw0 : w = 0
      · subst hw0
        simpa using (hA_zero s hs (by simpa using hw.symm)).symm
      · have hne : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ - w ≠ 0 ∧ ζ + w ≠ 0 := by
          intro ζ hζ
          rw [mem_sphere_zero_iff_norm] at hζ
          refine ⟨fun h0 => ?_, fun h0 => ?_⟩
          · rw [sub_eq_zero.mp h0] at hζ; linarith
          · rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hζ; linarith
        have hcont_g : ContinuousOn (fun ζ : ℂ => F (c s + ζ • u s)) (sphere (0 : ℂ) ρ) :=
          (hg_diff s hs).continuousOn.mono fun ζ hζ => by
            rw [mem_sphere_zero_iff_norm] at hζ; rw [mem_ball_zero_iff, hζ]; linarith
        have hint_p : CircleIntegrable (fun ζ => F (c s + ζ • u s) / (ζ - w)) 0 ρ :=
          (hcont_g.div (continuousOn_id.sub continuousOn_const)
            fun ζ hζ => (hne ζ hζ).1).circleIntegrable hρ.le
        have hint_m : CircleIntegrable (fun ζ => F (c s + ζ • u s) / (ζ - (-w))) 0 ρ :=
          (hcont_g.div (continuousOn_id.sub continuousOn_const)
            fun ζ hζ => by simpa [sub_neg_eq_add] using (hne ζ hζ).2).circleIntegrable hρ.le
        have hIp := hcauchy_pt s hs w (mem_ball_zero_iff.mpr hwn)
        have hIm := hcauchy_pt s hs (-w) (by rw [mem_ball_zero_iff, norm_neg]; exact hwn)
        have hAeq : A s = (F (c s + w • u s) + F (c s + (-w) • u s)) / 2 := by
          have hcg : ∮ ζ in C((0 : ℂ), ρ), id ζ * F (c s + ζ • u s) / (ζ ^ 2 - σ s) =
              (2 : ℂ)⁻¹ * ∮ ζ in C((0 : ℂ), ρ),
                (F (c s + ζ • u s) / (ζ - w) + F (c s + ζ • u s) / (ζ - (-w))) := by
            rw [← circleIntegral.integral_const_mul]
            refine circleIntegral.integral_congr hρ.le fun ζ hζ => ?_
            obtain ⟨h1, h2⟩ := hne ζ hζ
            have h12 : ζ ^ 2 - w ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero h2 h1
            simp only [id, ← hw, sub_neg_eq_add]; field_simp [h1, h2, h12]; ring
          change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * _ = _
          rw [hcg, circleIntegral.integral_add hint_p hint_m, hIp, hIm]
          field_simp [h2piI]
        have hBeq : B s = (F (c s + w • u s) - F (c s + (-w) • u s)) / (2 * w) := by
          have hcg : ∮ ζ in C((0 : ℂ), ρ), (1 : ℂ) * F (c s + ζ • u s) / (ζ ^ 2 - σ s) =
              (2 * w)⁻¹ * ∮ ζ in C((0 : ℂ), ρ),
                (F (c s + ζ • u s) / (ζ - w) - F (c s + ζ • u s) / (ζ - (-w))) := by
            rw [← circleIntegral.integral_const_mul]
            refine circleIntegral.integral_congr hρ.le fun ζ hζ => ?_
            obtain ⟨h1, h2⟩ := hne ζ hζ
            have h12 : ζ ^ 2 - w ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero h2 h1
            simp only [one_mul, ← hw, sub_neg_eq_add]; field_simp [h1, h2, h12]; ring
          change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * _ = _
          rw [hcg, circleIntegral.integral_sub hint_p hint_m, hIp, hIm]
          field_simp [h2piI, hw0]
        rw [hAeq, hBeq]; field_simp [hw0]; ring
    · intro s hs hσs
      refine ⟨hA_zero s hs hσs, ?_⟩
      have hcV : c s ∈ V := by simpa using hsubV s hs 0 (by simp [hρ])
      have hder : HasDerivAt (fun ζ : ℂ => F (c s + ζ • u s)) (fderiv ℂ F (c s) (u s)) 0 := by
        have hF0 : HasFDerivAt F (fderiv ℂ F (c s)) (c s + (0 : ℂ) • u s) := by
          simpa using ((hF _ hcV).differentiableAt (hV.mem_nhds hcV)).hasFDerivAt
        have hh := hF0.comp_hasDerivAt (0 : ℂ) (((hasDerivAt_id (0 : ℂ)).smul_const (u s)).const_add (c s)); rw [one_smul] at hh; exact hh
      have hc2 := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
        isOpen_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ))
        (hg_diff s hs) (mem_ball_self hρ)
      rw [hder.deriv] at hc2
      rw [← hc2]
      simp [B, hσs, smul_eq_mul, div_eq_inv_mul]
  · set w₀ : ℂ := (σ s₀) ^ ((1 : ℂ) / 2)
    have hw₀ : w₀ ^ 2 = σ s₀ := by
      simp only [w₀, ← Complex.cpow_nat_mul]
      rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
    obtain ⟨r, sq, hr, hsq_diff, hsq0, hsq⟩ := exists_hol_sqrt hσ0 hw₀
    have hp0 : c s₀ + w₀ • u s₀ ∈ V := hin w₀ hw₀
    have hm0 : c s₀ - w₀ • u s₀ ∈ V := by
      simpa [sub_eq_add_neg, neg_smul] using hin (-w₀) (by rw [neg_sq, hw₀])
    let W : CSpace m → ℂ := fun s => sq (σ s)
    let P : CSpace m → CSpace d := fun s => c s + W s • u s
    let Q : CSpace m → CSpace d := fun s => c s - W s • u s
    let S₀ : Set (CSpace m) := S ∩ σ ⁻¹' ball (σ s₀) r
    have hS₀ : IsOpen S₀ := hσ.continuousOn.isOpen_inter_preimage hS isOpen_ball
    have hW : DifferentiableOn ℂ W S₀ :=
      hsq_diff.comp (hσ.mono inter_subset_left) fun s hs => hs.2
    have hP : DifferentiableOn ℂ P S₀ :=
      (hc.mono inter_subset_left).add (hW.smul (hu.mono inter_subset_left))
    have hQ : DifferentiableOn ℂ Q S₀ :=
      (hc.mono inter_subset_left).sub (hW.smul (hu.mono inter_subset_left))
    let S₁ : Set (CSpace m) := (S₀ ∩ P ⁻¹' V) ∩ (S₀ ∩ Q ⁻¹' V)
    have hS₁ : IsOpen S₁ :=
      (hP.continuousOn.isOpen_inter_preimage hS₀ hV).inter
        (hQ.continuousOn.isOpen_inter_preimage hS₀ hV)
    have hs₀₁ : s₀ ∈ S₁ :=
      ⟨⟨⟨hs₀, mem_ball_self hr⟩, by simpa [P, W, hsq0] using hp0⟩,
        ⟨⟨hs₀, mem_ball_self hr⟩, by simpa [Q, W, hsq0] using hm0⟩⟩
    have hFP : DifferentiableOn ℂ (fun s => F (P s)) S₁ :=
      hF.comp (hP.mono fun s hs => hs.1.1) fun s hs => hs.1.2
    have hFQ : DifferentiableOn ℂ (fun s => F (Q s)) S₁ :=
      hF.comp (hQ.mono fun s hs => hs.1.1) fun s hs => hs.2.2
    have hW1 : DifferentiableOn ℂ W S₁ := hW.mono fun s hs => hs.1.1
    have hWne : ∀ s ∈ S₁, W s ≠ 0 := fun s hs => (hsq (σ s) hs.1.1.2).2
    refine ⟨S₁, fun s => (F (P s) + F (Q s)) / 2, fun s => (F (P s) - F (Q s)) / (2 * W s),
      hS₁, hs₀₁, fun s hs => hs.1.1.1,
      fun s hs => (((hFP s hs).add (hFQ s hs)).mul_const ((2 : ℂ)⁻¹)).congr (fun _ _ => div_eq_mul_inv _ _) (div_eq_mul_inv _ _),
      fun s hs => (((hFP s hs).sub (hFQ s hs)).mul ((differentiableAt_inv (mul_ne_zero two_ne_zero (hWne s hs))).comp_differentiableWithinAt s ((hW1 s hs).const_mul (2 : ℂ)))).congr (fun _ _ => div_eq_mul_inv _ _) (div_eq_mul_inv _ _),
      ?_, ?_⟩
    · intro s hs w hw
      have hws : w ^ 2 = W s ^ 2 := hw.trans (hsq (σ s) hs.1.1.2).1.symm
      have hW0 := hWne s hs
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hws with rfl | rfl
      · refine ⟨hs.1.2, ?_⟩
        field_simp [hW0]; ring
      · refine ⟨by simpa [Q, sub_eq_add_neg, neg_smul] using hs.2.2, ?_⟩
        have hqm : c s + (-W s) • u s = Q s := by simp [Q, neg_smul, sub_eq_add_neg]
        rw [hqm]; dsimp only; field_simp [hW0]; ring
    · intro s hs hσs
      obtain ⟨h1, h2⟩ := hsq (σ s) hs.1.1.2
      rw [hσs] at h1 h2
      exact absurd (eq_zero_of_pow_eq_zero h1) h2


def mkGerm {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} (f : E → ℂ) (hf : IsHolGermAt d E x f) : HolGerm d E x :=
  ⟨(f : Filter.Germ (𝓝 x) ℂ), f, hf, rfl⟩


lemma germInIdeal_iff {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {I : Ideal (HolGerm d E x)} {f : E → ℂ} (hf : IsHolGermAt d E x f) :
    GermInIdeal d I f ↔ mkGerm f hf ∈ I :=
  ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hf, hm⟩⟩

lemma mkGerm_congr {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {f₁ f₂ : E → ℂ} (h₁ : IsHolGermAt d E x f₁) (h₂ : IsHolGermAt d E x f₂)
    (heq : f₁ =ᶠ[𝓝 x] f₂) : mkGerm f₁ h₁ = mkGerm f₂ h₂ :=
  Subtype.ext (Filter.Germ.coe_eq.mpr heq)

/-- Evaluation `ℂ`-algebra homomorphism `𝒪_{E, x} →ₐ[ℂ] ℂ`. -/
def evalAlgHom (d : ℕ) (E : Type) [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    (x : E) : HolGerm d E x →ₐ[ℂ] ℂ where
  toFun g := g.1.liftOn (fun f => f x) fun _ _ h => h.self_of_nhds
  map_one' := rfl
  map_mul' g₁ g₂ := by
    obtain ⟨f₁, _, e₁⟩ := g₁.2; obtain ⟨f₂, _, e₂⟩ := g₂.2
    change (g₁.1 * g₂.1).liftOn _ _ = g₁.1.liftOn _ _ * g₂.1.liftOn _ _
    rw [← e₁, ← e₂]; rfl
  map_zero' := rfl
  map_add' g₁ g₂ := by
    obtain ⟨f₁, _, e₁⟩ := g₁.2; obtain ⟨f₂, _, e₂⟩ := g₂.2
    change (g₁.1 + g₂.1).liftOn _ _ = g₁.1.liftOn _ _ + g₂.1.liftOn _ _
    rw [← e₁, ← e₂]; rfl
  commutes' _ := rfl

@[simp] lemma evalAlgHom_mkGerm {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} (f : E → ℂ) (hf : IsHolGermAt d E x f) :
    evalAlgHom d E x (mkGerm f hf) = f x := rfl

/-- Nonvanishing evaluation gives a unit in `𝒪_{E, x}` (so `𝒪_{E, x}` is a local ring). -/
lemma isUnit_of_eval_ne_zero {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {g : HolGerm d E x} (hg : evalAlgHom d E x g ≠ 0) : IsUnit g := by
  obtain ⟨f, ⟨U, hU, hxU, hf⟩, he⟩ := g.2
  have hfx : f x ≠ 0 := by
    have : evalAlgHom d E x g = f x := by
      change g.1.liftOn _ _ = f x; rw [← he]; rfl
    rwa [← this]
  let U' : Set E := U ∩ {y | f y ≠ 0}
  have hU' : IsOpen U' :=
    hf.continuousOn.isOpen_inter_preimage hU isOpen_ne
  have hxU' : x ∈ U' := ⟨hxU, hfx⟩
  have hinv : IsHolGermAt d E x (fun y => (f y)⁻¹) := by
    refine ⟨U', hU', hxU', fun y hy => ?_⟩
    have hfy : MDifferentiableAt (cModel d) 𝓘(ℂ, ℂ) f y :=
      (hf y hy.1).mdifferentiableAt (hU.mem_nhds hy.1)
    have hi : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Inv.inv (f y) :=
      (differentiableAt_inv hy.2).mdifferentiableAt
    exact (hi.comp y hfy).mdifferentiableWithinAt
  refine isUnit_iff_exists_inv.mpr ⟨mkGerm (fun y => (f y)⁻¹) hinv, Subtype.ext ?_⟩
  change g.1 * ((fun y => (f y)⁻¹) : Filter.Germ (𝓝 x) ℂ) = ((fun _ : E => (1 : ℂ)) : Filter.Germ (𝓝 x) ℂ)
  rw [← he, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
  filter_upwards [hU'.mem_nhds hxU'] with y hy
  exact mul_inv_cancel₀ hy.2

/-- The unique maximal ideal `𝔪_{E, x} = ker(eval_x)` of `𝒪_{E, x}`. -/
def maxIdeal (d : ℕ) (E : Type) [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    (x : E) : Ideal (HolGerm d E x) :=
  RingHom.ker (evalAlgHom d E x).toRingHom

lemma mem_maxIdeal_iff {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {g : HolGerm d E x} : g ∈ maxIdeal d E x ↔ evalAlgHom d E x g = 0 := Iff.rfl

lemma le_maxIdeal_of_ne_top {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {I : Ideal (HolGerm d E x)} (hI : I ≠ ⊤) : I ≤ maxIdeal d E x := by
  intro g hg
  by_contra hne
  exact hI (Ideal.eq_top_of_isUnit_mem I hg (isUnit_of_eval_ne_zero hne))

lemma decompose_const_add_maxIdeal {d : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {x : E} (g : HolGerm d E x) :
    g - algebraMap ℂ (HolGerm d E x) (evalAlgHom d E x g) ∈ maxIdeal d E x := by
  simp [mem_maxIdeal_iff]

lemma finrank_quot_maxIdeal (d : ℕ) (E : Type) [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    (x : E) : Module.Finite ℂ (HolGerm d E x ⧸ maxIdeal d E x) ∧
      Module.finrank ℂ (HolGerm d E x ⧸ maxIdeal d E x) = 1 := by
  let φ : (HolGerm d E x ⧸ maxIdeal d E x) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (Submodule.restrictScalars ℂ (maxIdeal d E x)) (evalAlgHom d E x).toLinearMap
      fun _ hg => hg
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab => ?_, fun c => ⟨Ideal.Quotient.mk _ (algebraMap ℂ _ c), rfl⟩⟩
    obtain ⟨ga, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨gb, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact Ideal.Quotient.eq.mpr (show evalAlgHom d E x (ga - gb) = 0 by
      rw [map_sub, sub_eq_zero]; exact hab)
  let e : (HolGerm d E x ⧸ maxIdeal d E x) ≃ₗ[ℂ] ℂ := LinearEquiv.ofBijective φ hbij
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, Module.finrank_self]⟩

lemma eq_maxIdeal_of_finrank_one {d : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {x : E} {I : Ideal (HolGerm d E x)}
    [Module.Finite ℂ (HolGerm d E x ⧸ I)]
    (h1 : Module.finrank ℂ (HolGerm d E x ⧸ I) = 1) : I = maxIdeal d E x := by
  have hne : I ≠ ⊤ := by
    rintro rfl
    have : Subsingleton (HolGerm d E x ⧸ (⊤ : Ideal (HolGerm d E x))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    simp [Module.finrank_zero_of_subsingleton] at h1
  have hle : I ≤ maxIdeal d E x := le_maxIdeal_of_ne_top hne
  let q : (HolGerm d E x ⧸ I) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (Submodule.restrictScalars ℂ I) (evalAlgHom d E x).toLinearMap fun _ hg => hle hg
  have hsurj : Function.Surjective q := fun c => ⟨Ideal.Quotient.mk I (algebraMap ℂ _ c), rfl⟩
  have hinj : Function.Injective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (h1.trans (Module.finrank_self ℂ).symm)).mpr hsurj
  refine le_antisymm hle fun g hg => ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj ((show q (Ideal.Quotient.mk I g) = 0 from hg).trans (map_zero q).symm))

/-- Every ideal `I ⊆ 𝒪_{E, x}` of `ℂ`-colength `2` satisfies `𝔪_{E, x}² ≤ I < 𝔪_{E, x}`. -/
lemma sq_maxIdeal_le_of_finrank_two {d : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {x : E} {I : Ideal (HolGerm d E x)}
    [Module.Finite ℂ (HolGerm d E x ⧸ I)]
    (h2 : Module.finrank ℂ (HolGerm d E x ⧸ I) = 2) :
    maxIdeal d E x ^ 2 ≤ I ∧ I ≤ maxIdeal d E x := by
  have hne : I ≠ ⊤ := by
    rintro rfl
    have : Subsingleton (HolGerm d E x ⧸ (⊤ : Ideal (HolGerm d E x))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    simp [Module.finrank_zero_of_subsingleton] at h2
  have hle : I ≤ maxIdeal d E x := le_maxIdeal_of_ne_top hne
  refine ⟨?_, hle⟩
  let q : (HolGerm d E x ⧸ I) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (Submodule.restrictScalars ℂ I) (evalAlgHom d E x).toLinearMap
      fun _ hg => hle hg
  have hsurj : Function.Surjective q := fun c =>
    ⟨Ideal.Quotient.mk I (algebraMap ℂ _ c), rfl⟩
  have hker_fr : Module.finrank ℂ (LinearMap.ker q) = 1 := by
    have hrr := LinearMap.finrank_range_add_finrank_ker q
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, h2] at hrr
    omega
  have hne_m : ¬ maxIdeal d E x ≤ I := fun hm => by
    have := (finrank_quot_maxIdeal d E x).2
    rw [le_antisymm hle hm] at h2; omega
  obtain ⟨u, huM, huI⟩ : ∃ u ∈ maxIdeal d E x, u ∉ I := Set.not_subset.mp hne_m
  let ubar : LinearMap.ker q := ⟨Ideal.Quotient.mk I u, huM⟩
  have hubar_ne : ubar ≠ 0 := fun h0 =>
    huI (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0))
  have hspan : ∀ w : LinearMap.ker q, ∃ c : ℂ, w = c • ubar := by
    have hsp : Submodule.span ℂ ({ubar} : Set (LinearMap.ker q)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hubar_ne).trans hker_fr.symm)
    intro w
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsp ▸ Submodule.mem_top : w ∈ _)
    exact ⟨c, hc.symm⟩
  -- For every a ∈ maxIdeal, a * u ∈ I
  have hau : ∀ a ∈ maxIdeal d E x, a * u ∈ I := by
    intro a ha
    have haw : Ideal.Quotient.mk I (a * u) ∈ LinearMap.ker q :=
      Ideal.mul_mem_right u _ ha
    obtain ⟨c, hc⟩ := hspan ⟨Ideal.Quotient.mk I (a * u), haw⟩
    have hmem : (a - algebraMap ℂ _ c) * u ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have h1 : Ideal.Quotient.mk I (a * u) = c • Ideal.Quotient.mk I u :=
        congrArg Subtype.val hc
      have h2 : Ideal.Quotient.mk I ((a - algebraMap ℂ _ c) * u) =
          Ideal.Quotient.mk I (a * u) - c • Ideal.Quotient.mk I u := by
        rw [sub_mul, map_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        rfl
      rw [h2, h1, sub_self]
    by_cases hc0 : c = 0
    · simpa [hc0] using hmem
    · exfalso; apply huI
      have hunit : IsUnit (a - algebraMap ℂ _ c) := by
        apply isUnit_of_eval_ne_zero
        rw [map_sub, show evalAlgHom d E x a = 0 from ha, AlgHom.commutes, zero_sub, neg_ne_zero]
        exact hc0
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hunit
      have := I.mul_mem_left v hmem
      rwa [← mul_assoc, hv, one_mul] at this
  -- Now for any a, b ∈ maxIdeal, write b ≡ c • u (mod I), so a * b ≡ c • (a * u) ≡ 0 (mod I)!
  rw [pow_two, Ideal.mul_le]
  intro a ha b hb
  obtain ⟨c, hc⟩ := hspan ⟨Ideal.Quotient.mk I b, hb⟩
  have hbI : b - algebraMap ℂ _ c * u ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h1 : Ideal.Quotient.mk I b = c • Ideal.Quotient.mk I u := congrArg Subtype.val hc
    rw [map_sub, h1, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact sub_self _
  have hdecomp : a * b = a * (b - algebraMap ℂ _ c * u) + algebraMap ℂ _ c * (a * u) := by ring
  rw [hdecomp]
  exact I.add_mem (I.mul_mem_left a hbI) (I.mul_mem_left _ (hau a ha))

/-- In `𝒪_{ℂ^d, z₀}`, the differential `g ↦ fderiv ℂ f z₀` vanishes on `𝔪²`, and every element of
`𝔪` equals `∑ i, (fderiv ℂ f z₀ (e_i)) · (z_i - z₀_i)` modulo `𝔪²`! -/
noncomputable def derivLinearMap (d : ℕ) (z₀ : CSpace d) : HolGerm d (CSpace d) z₀ →ₗ[ℂ] (CSpace d →L[ℂ] ℂ) where
  toFun g := Classical.choose g.2 |> fun f => fderiv ℂ f z₀
  map_add' g₁ g₂ := by
    set f₁ := Classical.choose g₁.2
    set f₂ := Classical.choose g₂.2
    set f₁₂ := Classical.choose (g₁ + g₂).2
    obtain ⟨⟨U₁, hU₁, hz₁, hf₁⟩, e₁⟩ := Classical.choose_spec g₁.2
    obtain ⟨⟨U₂, hU₂, hz₂, hf₂⟩, e₂⟩ := Classical.choose_spec g₂.2
    obtain ⟨_, e₁₂⟩ := Classical.choose_spec (g₁ + g₂).2
    have hev : f₁₂ =ᶠ[𝓝 z₀] f₁ + f₂ := Filter.Germ.coe_eq.mp (by
      change (f₁₂ : Filter.Germ (𝓝 z₀) ℂ) = (f₁ : Filter.Germ (𝓝 z₀) ℂ) + (f₂ : Filter.Germ (𝓝 z₀) ℂ)
      rw [e₁₂, e₁, e₂]; rfl)
    have hd₁ : DifferentiableAt ℂ f₁ z₀ :=
      (mdifferentiableOn_iff_differentiableOn.mp hf₁ z₀ hz₁).differentiableAt (hU₁.mem_nhds hz₁)
    have hd₂ : DifferentiableAt ℂ f₂ z₀ :=
      (mdifferentiableOn_iff_differentiableOn.mp hf₂ z₀ hz₂).differentiableAt (hU₂.mem_nhds hz₂)
    exact hev.fderiv_eq.trans (fderiv_add hd₁ hd₂)
  map_smul' c g := by
    set f := Classical.choose g.2
    set fc := Classical.choose (c • g).2
    obtain ⟨⟨U, hU, hz, hf⟩, e⟩ := Classical.choose_spec g.2
    obtain ⟨_, ec⟩ := Classical.choose_spec (c • g).2
    have hev : fc =ᶠ[𝓝 z₀] fun y => c * f y := Filter.Germ.coe_eq.mp (by
      rw [ec, Algebra.smul_def, Subring.coe_mul, ← e]; rfl)
    have hd : DifferentiableAt ℂ f z₀ :=
      (mdifferentiableOn_iff_differentiableOn.mp hf z₀ hz).differentiableAt (hU.mem_nhds hz)
    simp only [RingHom.id_apply]
    exact hev.fderiv_eq.trans (fderiv_const_mul hd c)

lemma derivLinearMap_mkGerm {d : ℕ} {z₀ : CSpace d} (f : CSpace d → ℂ)
    (hf : IsHolGermAt d (CSpace d) z₀ f) :
    derivLinearMap d z₀ (mkGerm f hf) = fderiv ℂ f z₀ := by
  set f' := Classical.choose (mkGerm f hf).2
  obtain ⟨_, e'⟩ := Classical.choose_spec (mkGerm f hf).2
  exact (Filter.Germ.coe_eq.mp e').fderiv_eq

lemma derivLinearMap_eq_zero_of_mem_sq {d : ℕ} {z₀ : CSpace d} {g : HolGerm d (CSpace d) z₀}
    (hg : g ∈ maxIdeal d (CSpace d) z₀ ^ 2) :
    derivLinearMap d z₀ g = 0 := by
  rw [pow_two] at hg
  refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) (fun x y hx hy => by
    rw [map_add, hx, hy, add_zero])
  obtain ⟨fa, ⟨Ua, hUa, hza, hfa⟩, ea⟩ := a.2
  obtain ⟨fb, ⟨Ub, hUb, hzb, hfb⟩, eb⟩ := b.2
  have hfa0 : fa z₀ = 0 := by
    change evalAlgHom d (CSpace d) z₀ a = 0 at ha
    change a.1.liftOn _ _ = 0 at ha; rwa [← ea] at ha
  have hfb0 : fb z₀ = 0 := by
    change evalAlgHom d (CSpace d) z₀ b = 0 at hb
    change b.1.liftOn _ _ = 0 at hb; rwa [← eb] at hb
  have hfab : IsHolGermAt d (CSpace d) z₀ (fa * fb) := ⟨Ua ∩ Ub, hUa.inter hUb, ⟨hza, hzb⟩,
      (hfa.mono inter_subset_left).mul (hfb.mono inter_subset_right)⟩
  have hab : a * b = mkGerm (fa * fb) hfab :=
    Subtype.ext (by change a.1 * b.1 = _; rw [← ea, ← eb]; rfl)
  have hda : DifferentiableAt ℂ fa z₀ :=
    (mdifferentiableOn_iff_differentiableOn.mp hfa z₀ hza).differentiableAt (hUa.mem_nhds hza)
  have hdb : DifferentiableAt ℂ fb z₀ :=
    (mdifferentiableOn_iff_differentiableOn.mp hfb z₀ hzb).differentiableAt (hUb.mem_nhds hzb)
  rw [hab, derivLinearMap_mkGerm]
  exact ((hda.hasFDerivAt.mul hdb.hasFDerivAt).fderiv).trans (by rw [hfa0, hfb0]; ext v; simp)

/-- Hadamard's lemma for holomorphic germs on `ℂ^d`: if `f z₀ = 0` and `f` is `C^∞` over `ℂ` on a
ball around `z₀`, then `[f]_{z₀} ∈ span {[z_i - z₀_i]_{z₀}}`, so `𝔪` is generated by the
coordinate germs `z_i - z₀_i`! -/
lemma isHolGermAt_coord (d : ℕ) (z₀ : CSpace d) (i : Fin d) :
    IsHolGermAt d (CSpace d) z₀ (fun z => z i - z₀ i) :=
  ⟨univ, isOpen_univ, mem_univ z₀, mdifferentiableOn_iff_differentiableOn.mpr
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).differentiableOn).sub_const (z₀ i))⟩

lemma mem_maxIdeal_eq_sum_coord {d : ℕ} {z₀ : CSpace d}
    (hhol_smooth : ∀ {U : Set (CSpace d)}, IsOpen U → ∀ {f : CSpace d → ℂ},
      DifferentiableOn ℂ f U → ContDiffOn ℂ ∞ f U)
    (g : HolGerm d (CSpace d) z₀) (hg : g ∈ maxIdeal d (CSpace d) z₀) :
    ∃ h : Fin d → HolGerm d (CSpace d) z₀,
      g = ∑ i : Fin d, h i * mkGerm (fun z => z i - z₀ i)
        ⟨univ, isOpen_univ, mem_univ z₀,
          mdifferentiableOn_iff_differentiableOn.mpr
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).differentiableOn).sub_const (z₀ i))⟩ := by
  obtain ⟨f, ⟨U, hU, hzU, hf⟩, eg⟩ := g.2
  have hf' : DifferentiableOn ℂ f U := mdifferentiableOn_iff_differentiableOn.mp hf
  have hfz₀ : f z₀ = 0 := by
    change g.1.liftOn _ _ = 0 at hg; rwa [← eg] at hg
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z₀ hzU
  have hfc : ContDiffOn ℂ ∞ f (ball z₀ r) := hhol_smooth isOpen_ball (hf'.mono hrU)
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by decide
  have hfder_diff : ∀ i : Fin d, DifferentiableOn ℂ
      (fun z => fderiv ℂ f z (Pi.single i 1)) (ball z₀ r) := by
    intro i
    have hcd : ContDiffOn ℂ ∞ (fderiv ℂ f) (ball z₀ r) :=
      hfc.fderiv_of_isOpen isOpen_ball (by simp)
    have hd : DifferentiableOn ℂ (fderiv ℂ f) (ball z₀ r) :=
      hcd.differentiableOn (by simp)
    exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).differentiable.comp_differentiableOn hd
  -- Define h_i(z) = ∫ t in (0:ℝ)..1, fderiv ℂ f (z₀ + t • (z - z₀)) (e_i)
  let hi : Fin d → CSpace d → ℂ := fun i z =>
    ∫ t in (0 : ℝ)..1, fderiv ℂ f (z₀ + (t : ℂ) • (z - z₀)) (Pi.single i 1)
  have hseg : ∀ z ∈ ball z₀ r, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + (t : ℂ) • (z - z₀) ∈ ball z₀ r := by
    intro z hz t ht
    rw [mem_ball, dist_self_add_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1,
      ← dist_eq_norm]
    calc t * dist z z₀ ≤ 1 * dist z z₀ := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
      _ < r := by simpa using mem_ball.mp hz
  have hftc : ∀ z ∈ ball z₀ r, f z = ∑ i : Fin d, hi i z * (z i - z₀ i) := by
    intro z hz
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (z₀ + (s : ℂ) • (z - z₀)))
          (fderiv ℂ f (z₀ + (t : ℂ) • (z - z₀)) (z - z₀)) t := by
      intro t ht
      rw [uIcc_of_le (zero_le_one' ℝ)] at ht
      have hp := hseg z hz t ht
      have hfd : HasFDerivAt f (fderiv ℂ f (z₀ + (t : ℂ) • (z - z₀)))
          (z₀ + (t : ℂ) • (z - z₀)) :=
        ((hf' _ (hrU hp)).differentiableAt (hU.mem_nhds (hrU hp))).hasFDerivAt
      have hlin : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) • (z - z₀)) (z - z₀) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).smul_const (z - z₀)).const_add z₀
      exact (hfd.restrictScalars ℝ).comp_hasDerivAt t hlin
    have hint : IntervalIntegrable
        (fun t : ℝ => fderiv ℂ f (z₀ + (t : ℂ) • (z - z₀)) (z - z₀))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      have hcf : ContinuousOn (fderiv ℂ f) (ball z₀ r) :=
        hfc.continuousOn_fderiv_of_isOpen isOpen_ball h1inf
      exact ((ContinuousLinearMap.apply ℂ ℂ (z - z₀)).continuous.comp_continuousOn
        (hcf.comp (continuous_const.add
          (Complex.continuous_ofReal.smul continuous_const)).continuousOn
          fun t ht => hseg z hz t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)))
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [Complex.ofReal_one, one_smul, add_sub_cancel, Complex.ofReal_zero, zero_smul,
      add_zero, hfz₀, sub_zero] at h1
    rw [← h1]
    have hexp : ∀ t : ℝ, fderiv ℂ f (z₀ + (t : ℂ) • (z - z₀)) (z - z₀) =
        ∑ i : Fin d, fderiv ℂ f (z₀ + (t : ℂ) • (z - z₀)) (Pi.single i 1) * (z i - z₀ i) := by
      intro t
      have hv : z - z₀ = ∑ i : Fin d, (z i - z₀ i) • (Pi.single i (1 : ℂ) : CSpace d) := by
        ext j; simp [Pi.single_apply]
      exact (congrArg (fderiv ℂ f (z₀ + (t : ℂ) • (z - z₀))) hv).trans (by simp [map_sum, map_smul, smul_eq_mul, mul_comm])
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [hi, intervalIntegral.integral_mul_const]
    · intro i _
      refine ContinuousOn.intervalIntegrable ?_
      exact ((hfder_diff i).continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).continuousOn
        fun t ht => hseg z hz t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)).mul continuousOn_const
  have hhi_hol : ∀ i : Fin d, IsHolGermAt d (CSpace d) z₀ (hi i) := by
    intro i
    let gi := fun z => fderiv ℂ f z (Pi.single i 1)
    have hgi : DifferentiableOn ℂ gi (ball z₀ r) := hfder_diff i
    have hgi_c : ContDiffOn ℂ ∞ gi (ball z₀ r) := hhol_smooth isOpen_ball hgi
    have hcb : closedBall z₀ (r / 2) ⊆ ball z₀ r := closedBall_subset_ball (half_lt_self hr)
    obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ (r / 2)).exists_bound_of_continuousOn
      ((hgi_c.continuousOn_fderiv_of_isOpen isOpen_ball h1inf).norm.mono hcb)
    refine ⟨ball z₀ (r / 2), isOpen_ball, mem_ball_self (half_pos hr),
      mdifferentiableOn_iff_differentiableOn.mpr fun z₁ hz₁ => ?_⟩
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.mp isOpen_ball z₁ hz₁
    have hseg2 : ∀ z ∈ ball z₀ (r / 2), ∀ t ∈ Icc (0 : ℝ) 1,
        z₀ + (t : ℂ) • (z - z₀) ∈ closedBall z₀ (r / 2) := by
      intro z hz t ht
      rw [mem_closedBall, dist_self_add_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg ht.1, ← dist_eq_norm]
      calc t * dist z z₀ ≤ 1 * dist z z₀ := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
        _ ≤ r / 2 := by linarith [mem_ball.mp hz]
    let F' : CSpace d → ℝ → CSpace d →L[ℂ] ℂ := fun z t =>
      (t : ℂ) • fderiv ℂ gi (z₀ + (t : ℂ) • (z - z₀))
    have h1m : ∀ᶠ z in 𝓝 z₁, MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ => gi (z₀ + (t : ℂ) • (z - z₀)))
        (MeasureTheory.volume.restrict (uIoc 0 1)) := by
      filter_upwards [ball_mem_nhds z₁ hε] with z hz
      exact ((hgi.continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).continuousOn
        fun t ht => hcb (hseg2 z (hεB hz) t (uIcc_of_le (zero_le_one' ℝ) ▸ ht))).aestronglyMeasurable
          measurableSet_uIcc).mono_measure
          (MeasureTheory.Measure.restrict_mono uIoc_subset_uIcc le_rfl)
    have h2m : IntervalIntegrable (fun t : ℝ => gi (z₀ + (t : ℂ) • (z₁ - z₀)))
        MeasureTheory.volume 0 1 :=
      (hgi.continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).continuousOn
        fun t ht => hcb (hseg2 z₁ hz₁ t (uIcc_of_le (zero_le_one' ℝ) ▸ ht))).intervalIntegrable
    have h3m : MeasureTheory.AEStronglyMeasurable (F' z₁)
        (MeasureTheory.volume.restrict (uIoc 0 1)) := by
      have hcF : ContinuousOn (F' z₁) (uIcc (0 : ℝ) 1) :=
        Complex.continuous_ofReal.continuousOn.smul
          ((hgi_c.continuousOn_fderiv_of_isOpen isOpen_ball h1inf).comp
            (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).continuousOn
            fun t ht => hcb (hseg2 z₁ hz₁ t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)))
      exact (hcF.aestronglyMeasurable measurableSet_uIcc).mono_measure
        (MeasureTheory.Measure.restrict_mono uIoc_subset_uIcc le_rfl)
    have h4m : ∀ᵐ t ∂MeasureTheory.volume, t ∈ uIoc (0 : ℝ) 1 →
        ∀ z ∈ ball z₁ ε, ‖F' z t‖ ≤ max B 0 :=
      Eventually.of_forall fun t ht z hz => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one' ℝ) ▸ uIoc_subset_uIcc ht
        simp only [F', norm_smul, Complex.norm_real, Real.norm_of_nonneg ht'.1]
        calc t * ‖fderiv ℂ gi (z₀ + (t : ℂ) • (z - z₀))‖
            ≤ 1 * max B 0 := mul_le_mul ht'.2
              ((by simpa using hB _ (hseg2 z (hεB hz) t ht') : ‖fderiv ℂ gi _‖ ≤ B).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_one
          _ = max B 0 := one_mul _
    have h5m : ∀ᵐ t ∂MeasureTheory.volume, t ∈ uIoc (0 : ℝ) 1 →
        ∀ z ∈ ball z₁ ε, HasFDerivAt (fun y => gi (z₀ + (t : ℂ) • (y - z₀))) (F' z t) z :=
      Eventually.of_forall fun t ht z hz => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one' ℝ) ▸ uIoc_subset_uIcc ht
        have hp := hcb (hseg2 z (hεB hz) t ht')
        have hgfd := ((hgi _ hp).differentiableAt (isOpen_ball.mem_nhds hp)).hasFDerivAt
        have hl : HasFDerivAt (fun y : CSpace d => z₀ + (t : ℂ) • (y - z₀))
            ((t : ℂ) • ContinuousLinearMap.id ℂ (CSpace d)) z :=
          (((hasFDerivAt_id z).sub_const z₀).const_smul (t : ℂ)).const_add z₀
        exact ((hgfd.comp z hl).congr_fderiv (by ext v; simp [F']) : HasFDerivAt _ (F' z t) z)
    exact (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := F') (bound := fun _ => max B 0) (ball_mem_nhds z₁ hε) h1m h2m h3m h4m intervalIntegrable_const
      h5m).differentiableAt.differentiableWithinAt
  refine ⟨fun i => mkGerm (hi i) (hhi_hol i), Subtype.ext ?_⟩
  rw [← eg, AddSubmonoidClass.coe_finsetSum]
  have hsum_coe : (∑ i : Fin d, ((mkGerm (hi i) (hhi_hol i) *
      mkGerm (fun z => z i - z₀ i) (isHolGermAt_coord d z₀ i)) : HolGerm d (CSpace d) z₀).1) =
      ((fun z => ∑ i : Fin d, hi i z * (z i - z₀ i)) : Filter.Germ (𝓝 z₀) ℂ) := by
    change (∑ i : Fin d, ((hi i : Filter.Germ (𝓝 z₀) ℂ) *
      ((fun z : CSpace d => z i - z₀ i) : Filter.Germ (𝓝 z₀) ℂ))) = _
    have h := (map_sum (Filter.Germ.coeRingHom (𝓝 z₀)) (fun i => fun z : CSpace d => hi i z * (z i - z₀ i)) Finset.univ).symm
    exact h.trans (congrArg _ (funext fun z => Finset.sum_apply z Finset.univ _))
  rw [hsum_coe, Filter.Germ.coe_eq]
  filter_upwards [ball_mem_nhds z₀ hr] with z hz using hftc z hz

/-- Complete classification of ideals of colength `2` in `𝒪_{ℂ^d, z₀}`:
every `I` with `finrank ℂ (𝒪 ⧸ I) = 2` equals `{g | g(z₀) = 0 ∧ (Dg)(z₀)(v) = 0}` for some
`v : CSpace d` with `v ≠ 0`, and conversely every `v ≠ 0` gives an ideal of colength `2`! -/
noncomputable def doubleIdealCoord (d : ℕ) (z₀ v : CSpace d) : Ideal (HolGerm d (CSpace d) z₀) where
  carrier := {g | evalAlgHom d (CSpace d) z₀ g = 0 ∧ derivLinearMap d z₀ g v = 0}
  add_mem' := fun ⟨h1, d1⟩ ⟨h2, d2⟩ =>
    ⟨by simp [map_add, h1, h2], by simp [map_add, d1, d2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c g := fun ⟨hg, dg⟩ => by
    refine ⟨by simp [smul_eq_mul, map_mul, hg], ?_⟩
    obtain ⟨fc, ⟨Uc, hUc, hzc, hfc⟩, ec⟩ := c.2
    obtain ⟨fg, ⟨Ug, hUg, hzg, hfg⟩, eg⟩ := g.2
    have hfg0 : fg z₀ = 0 := by change g.1.liftOn _ _ = 0 at hg; rwa [← eg] at hg
    have hfg' : IsHolGermAt d (CSpace d) z₀ fg := ⟨Ug, hUg, hzg, hfg⟩
    have hdg0 : fderiv ℂ fg z₀ v = 0 := by
      have hge : g = mkGerm fg hfg' := Subtype.ext eg.symm
      rw [hge, derivLinearMap_mkGerm] at dg; exact dg
    have hfcg : IsHolGermAt d (CSpace d) z₀ (fc * fg) := ⟨Uc ∩ Ug, hUc.inter hUg, ⟨hzc, hzg⟩,
        (hfc.mono inter_subset_left).mul (hfg.mono inter_subset_right)⟩
    have hcg : c • g = mkGerm (fc * fg) hfcg :=
      Subtype.ext (by change c.1 * g.1 = _; rw [← ec, ← eg]; rfl)
    have hdc : DifferentiableAt ℂ fc z₀ :=
      (mdifferentiableOn_iff_differentiableOn.mp hfc z₀ hzc).differentiableAt (hUc.mem_nhds hzc)
    have hdg : DifferentiableAt ℂ fg z₀ :=
      (mdifferentiableOn_iff_differentiableOn.mp hfg z₀ hzg).differentiableAt (hUg.mem_nhds hzg)
    rw [hcg, derivLinearMap_mkGerm]
    rw [(hdc.hasFDerivAt.mul hdg.hasFDerivAt).fderiv]; simp [hfg0, hdg0]

lemma finrank_quot_doubleIdealCoord {d : ℕ} (z₀ : CSpace d) {v : CSpace d} (hv : v ≠ 0) :
    Module.Finite ℂ (HolGerm d (CSpace d) z₀ ⧸ doubleIdealCoord d z₀ v) ∧
      Module.finrank ℂ (HolGerm d (CSpace d) z₀ ⧸ doubleIdealCoord d z₀ v) = 2 := by
  obtain ⟨k, hvk⟩ : ∃ k : Fin d, v k ≠ 0 := Function.ne_iff.mp hv
  let L : HolGerm d (CSpace d) z₀ →ₗ[ℂ] (ℂ × ℂ) :=
    LinearMap.prod (evalAlgHom d (CSpace d) z₀).toLinearMap
      ((ContinuousLinearMap.apply ℂ ℂ v).toLinearMap.comp (derivLinearMap d z₀))
  let φ : (HolGerm d (CSpace d) z₀ ⧸ doubleIdealCoord d z₀ v) →ₗ[ℂ] (ℂ × ℂ) :=
    Submodule.liftQ (Submodule.restrictScalars ℂ (doubleIdealCoord d z₀ v)) L
      fun g hg => Prod.ext hg.1 hg.2
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab => ?_, fun ⟨c₀, c₁⟩ => ?_⟩
    · obtain ⟨ga, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨gb, rfl⟩ := Ideal.Quotient.mk_surjective b
      apply Ideal.Quotient.eq.mpr
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      change evalAlgHom _ _ _ ga = evalAlgHom _ _ _ gb at h1
      change derivLinearMap _ _ ga v = derivLinearMap _ _ gb v at h2
      exact ⟨by simp [map_sub, h1], by simp [map_sub, h2]⟩
    · let f : CSpace d → ℂ := fun z => c₀ + (c₁ / v k) * (z k - z₀ k)
      have hf : IsHolGermAt d (CSpace d) z₀ f :=
        ⟨univ, isOpen_univ, mem_univ z₀, mdifferentiableOn_iff_differentiableOn.mpr
          ((differentiableOn_const c₀).add
            ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k).differentiableOn).sub_const (z₀ k)).const_mul _))⟩
      refine ⟨Ideal.Quotient.mk _ (mkGerm f hf), Prod.ext (by change f z₀ = c₀; simp [f]) ?_⟩
      change derivLinearMap d z₀ (mkGerm f hf) v = c₁
      rw [derivLinearMap_mkGerm]
      have hfd : HasFDerivAt f
          ((c₁ / v k) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k) z₀ := by
        simpa [f] using (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
          k).hasFDerivAt.sub_const (z₀ k)).const_mul (c₁ / v k)).const_add c₀
      rw [hfd.fderiv]
      simp [smul_eq_mul, div_mul_cancel₀ c₁ hvk]
  let e := LinearEquiv.ofBijective φ hbij
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]⟩

lemma eq_doubleIdealCoord_of_finrank_two {d : ℕ} {z₀ : CSpace d}
    (hhol_smooth : ∀ {U : Set (CSpace d)}, IsOpen U → ∀ {f : CSpace d → ℂ},
      DifferentiableOn ℂ f U → ContDiffOn ℂ ∞ f U)
    {I : Ideal (HolGerm d (CSpace d) z₀)} [Module.Finite ℂ (HolGerm d (CSpace d) z₀ ⧸ I)]
    (h2 : Module.finrank ℂ (HolGerm d (CSpace d) z₀ ⧸ I) = 2) :
    ∃ v : CSpace d, v ≠ 0 ∧ I = doubleIdealCoord d z₀ v := by
  obtain ⟨hsq, hle⟩ := sq_maxIdeal_le_of_finrank_two h2
  let zk : Fin d → HolGerm d (CSpace d) z₀ := fun i =>
    mkGerm (fun z => z i - z₀ i) ⟨univ, isOpen_univ, mem_univ z₀,
      mdifferentiableOn_iff_differentiableOn.mpr
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).differentiableOn).sub_const (z₀ i))⟩
  have hzk_mem : ∀ i, zk i ∈ maxIdeal d (CSpace d) z₀ := fun i => by
    change (fun z : CSpace d => z i - z₀ i) z₀ = 0; simp
  -- Define linear functional Λ : CSpace d →ₗ[ℂ] (𝒪 ⧸ I) by Λ(w) = ∑ w_i [zk i]
  have hmod_sq : ∀ g ∈ maxIdeal d (CSpace d) z₀,
      g - ∑ i : Fin d, algebraMap ℂ _ (derivLinearMap d z₀ g (Pi.single i 1)) * zk i ∈
        maxIdeal d (CSpace d) z₀ ^ 2 := by
    intro g hg
    obtain ⟨h, hgh⟩ := mem_maxIdeal_eq_sum_coord hhol_smooth g hg
    -- Evaluate derivLinearMap of g using hgh
    have hzk_der : ∀ i, derivLinearMap d z₀ (zk i) =
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i := fun i => by
      exact derivLinearMap_mkGerm (fun z => z i - z₀ i) (isHolGermAt_coord d z₀ i) |>.trans <| by
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).hasFDerivAt.sub_const (z₀ i)).fderiv
    have hterm : ∀ i, h i * zk i -
        algebraMap ℂ _ (evalAlgHom d (CSpace d) z₀ (h i)) * zk i ∈
        maxIdeal d (CSpace d) z₀ ^ 2 := fun i => by
      rw [← sub_mul, pow_two]
      exact Ideal.mul_mem_mul (decompose_const_add_maxIdeal (h i)) (hzk_mem i)
    have hdiff_sq : g - ∑ i : Fin d, algebraMap ℂ _ (evalAlgHom d (CSpace d) z₀ (h i)) * zk i ∈
        maxIdeal d (CSpace d) z₀ ^ 2 := by
      rw [hgh, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun i _ => hterm i
    have hder_eq : ∀ j : Fin d, derivLinearMap d z₀ g (Pi.single j 1) =
        evalAlgHom d (CSpace d) z₀ (h j) := fun j => by
      have h0 := derivLinearMap_eq_zero_of_mem_sq hdiff_sq
      rw [map_sub, sub_eq_zero] at h0
      have := congrArg (fun L : CSpace d →L[ℂ] ℂ => L (Pi.single j 1)) h0
      simp only [map_sum, show ∀ i, algebraMap ℂ _ (evalAlgHom d (CSpace d) z₀ (h i)) * zk i =
          (evalAlgHom d (CSpace d) z₀ (h i)) • zk i from fun i => (Algebra.smul_def _ _).symm,
        map_smul, hzk_der, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul] at this
      simpa using this
    simpa only [hder_eq] using hdiff_sq
  -- Pick u ∈ maxIdeal \ I; then every g ∈ maxIdeal is c_g • u (mod I), defining μ : (CSpace d →ₗ ℂ) → ℂ
  have hne_m : ¬ maxIdeal d (CSpace d) z₀ ≤ I := fun hm => by
    have := (finrank_quot_maxIdeal d (CSpace d) z₀).2
    rw [le_antisymm hle hm] at h2; omega
  obtain ⟨u, huM, huI⟩ := Set.not_subset.mp hne_m
  let q : (HolGerm d (CSpace d) z₀ ⧸ I) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (Submodule.restrictScalars ℂ I) (evalAlgHom d (CSpace d) z₀).toLinearMap
      fun _ hg => hle hg
  have hker_fr : Module.finrank ℂ (LinearMap.ker q) = 1 := by
    have hsurj : Function.Surjective q := fun c =>
      ⟨Ideal.Quotient.mk I (algebraMap ℂ _ c), rfl⟩
    have hrr := LinearMap.finrank_range_add_finrank_ker q
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, h2] at hrr
    omega
  let ubar : LinearMap.ker q := ⟨Ideal.Quotient.mk I u, huM⟩
  have hubar_ne : ubar ≠ 0 := fun h0 =>
    huI (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0))
  have hsp : Submodule.span ℂ ({ubar} : Set (LinearMap.ker q)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hubar_ne).trans hker_fr.symm)
  have hcoord : ∀ i : Fin d, ∃ v_i : ℂ,
      (⟨Ideal.Quotient.mk I (zk i), hzk_mem i⟩ : LinearMap.ker q) = v_i • ubar := fun i => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsp ▸ Submodule.mem_top)
    exact ⟨c, hc.symm⟩
  let v : CSpace d := fun i => Classical.choose (hcoord i)
  have hvi : ∀ i : Fin d, Ideal.Quotient.mk I (zk i) = v i • Ideal.Quotient.mk I u := fun i =>
    congrArg Subtype.val (Classical.choose_spec (hcoord i))
  have hmk_eq : ∀ g ∈ maxIdeal d (CSpace d) z₀,
      Ideal.Quotient.mk I g = (derivLinearMap d z₀ g v) • Ideal.Quotient.mk I u := by
    intro g hg
    have h1 : Ideal.Quotient.mk I g = Ideal.Quotient.mk I
        (∑ i : Fin d, algebraMap ℂ _ (derivLinearMap d z₀ g (Pi.single i 1)) * zk i) :=
      Ideal.Quotient.eq.mpr (hsq (hmod_sq g hg))
    rw [h1, map_sum]
    have h2 : (∑ i : Fin d, Ideal.Quotient.mk I
        (algebraMap ℂ _ (derivLinearMap d z₀ g (Pi.single i 1)) * zk i)) =
        (∑ i : Fin d, derivLinearMap d z₀ g (Pi.single i 1) * v i) • Ideal.Quotient.mk I u := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Algebra.smul_def]
      change derivLinearMap d z₀ g (Pi.single i 1) • Ideal.Quotient.mk I (zk i) = _
      rw [hvi i, smul_smul]
    rw [h2]; congr 1
    have hv_sum : v = ∑ i : Fin d, v i • (Pi.single i (1 : ℂ) : CSpace d) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [hv_sum]
    simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have := hmk_eq u huM
    simp [hv0] at this
    exact huI (Ideal.Quotient.eq_zero_iff_mem.mp this)
  refine ⟨v, hv_ne, Submodule.ext fun g => ?_⟩
  constructor
  · intro hg
    refine ⟨hle hg, ?_⟩
    have h0 := hmk_eq g (hle hg)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg] at h0
    exact (smul_eq_zero.mp h0.symm).resolve_right fun hu0 =>
      huI (Ideal.Quotient.eq_zero_iff_mem.mp hu0)
  · rintro ⟨hg0, hgv⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [hmk_eq g hg0, hgv, zero_smul]



def phiModel (r : ℕ) (c u : Fin r → ℂ) (σ : ℂ) : ℂ :=
  (∑ i : Fin r, c i * u i) ^ 2 + (∑ i : Fin r, (c i) ^ 2) +
    σ * (1 + ∑ i : Fin r, (u i) ^ 2)

lemma phiModel_sum_sq {s : ℕ} (c₀ u₀ : ℂ) (c' u' : Fin s → ℂ) (σ γ : ℂ)
    (hu₀ : u₀ ≠ 0) (hγ : γ ^ 2 = 1 + ∑ j : Fin s, (u' j) ^ 2) (hγ1 : 1 + γ ≠ 0) :
    let v : Fin s → ℂ := fun j => c' j * u₀ - c₀ * u' j
    let Y : ℂ := 1 + u₀ ^ 2 + ∑ j : Fin s, (u' j) ^ 2
    let Xt : ℂ := σ + c₀ ^ 2 + (∑ j : Fin s, (c' j) ^ 2) - (∑ j : Fin s, (v j) ^ 2) / u₀ ^ 2
    let z₀ : ℂ := (Xt + Y) / 2
    let z₁ : ℂ := (Xt - Y) / (2 * Complex.I)
    let uv : ℂ := ∑ j : Fin s, u' j * v j
    let z' : Fin s → ℂ := fun j => (v j + uv / (1 + γ) * u' j) / u₀
    z₀ ^ 2 + z₁ ^ 2 + (∑ j : Fin s, (z' j) ^ 2) =
      (c₀ * u₀ + ∑ j : Fin s, c' j * u' j) ^ 2 +
        (c₀ ^ 2 + ∑ j : Fin s, (c' j) ^ 2) +
        σ * (1 + u₀ ^ 2 + ∑ j : Fin s, (u' j) ^ 2) := by
  intro v Y Xt z₀ z₁ uv z'
  set U2 : ℂ := ∑ j : Fin s, (u' j) ^ 2
  set C2 : ℂ := ∑ j : Fin s, (c' j) ^ 2
  set CU : ℂ := ∑ j : Fin s, c' j * u' j
  set V2 : ℂ := ∑ j : Fin s, (v j) ^ 2
  have hV2 : V2 = u₀ ^ 2 * C2 - 2 * c₀ * u₀ * CU + c₀ ^ 2 * U2 := by
    have h1 : ∀ j : Fin s, (v j) ^ 2 =
        u₀ ^ 2 * (c' j) ^ 2 - 2 * c₀ * u₀ * (c' j * u' j) + c₀ ^ 2 * (u' j) ^ 2 :=
      fun j => by simp only [v]; ring
    simp only [V2, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      C2, CU, U2]
  have huv : uv = u₀ * CU - c₀ * U2 := by
    have h1 : ∀ j : Fin s, u' j * v j = u₀ * (c' j * u' j) - c₀ * (u' j) ^ 2 :=
      fun j => by simp only [v]; ring
    simp only [uv, h1, Finset.sum_sub_distrib, ← Finset.mul_sum, CU, U2]
  have hZ' : (∑ j : Fin s, (z' j) ^ 2) = (V2 + uv ^ 2) / u₀ ^ 2 := by
    set α : ℂ := uv / (1 + γ)
    have hpt : ∀ j : Fin s, (z' j) ^ 2 =
        (u₀ ^ 2)⁻¹ * ((v j) ^ 2 + 2 * α * (u' j * v j) + α ^ 2 * (u' j) ^ 2) := fun j => by
      change ((v j + α * u' j) / u₀) ^ 2 = _
      field_simp [hu₀]; ring
    have hsum : (∑ j : Fin s, (z' j) ^ 2) = (u₀ ^ 2)⁻¹ * (V2 + 2 * α * uv + α ^ 2 * U2) := by
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [hsum, div_eq_inv_mul]
    congr 1
    have hU2 : U2 = γ ^ 2 - 1 := by linear_combination -hγ
    rw [hU2]; simp only [α]; field_simp [hγ1]; ring
  have hz01 : z₀ ^ 2 + z₁ ^ 2 = Xt * Y := by
    simp only [z₀, z₁, div_pow, mul_pow, Complex.I_sq]; ring
  rw [hz01, hZ']
  change (σ + c₀ ^ 2 + C2 - V2 / u₀ ^ 2) * (1 + u₀ ^ 2 + U2) + (V2 + uv ^ 2) / u₀ ^ 2 =
    (c₀ * u₀ + CU) ^ 2 + (c₀ ^ 2 + C2) + σ * (1 + u₀ ^ 2 + U2)
  rw [hV2, huv]
  field_simp [hu₀]
  ring

lemma rank1_left_inv {s : ℕ} (c₀ u₀ : ℂ) (u' : Fin s → ℂ) (γ : ℂ)
    (hu₀ : u₀ ≠ 0) (hγ : γ ^ 2 = 1 + ∑ j : Fin s, (u' j) ^ 2)
    (hγ0 : γ ≠ 0) (hγ1 : 1 + γ ≠ 0) (c' : Fin s → ℂ) :
    let v : Fin s → ℂ := fun j => c' j * u₀ - c₀ * u' j
    let uv : ℂ := ∑ j : Fin s, u' j * v j
    let z' : Fin s → ℂ := fun j => (v j + uv / (1 + γ) * u' j) / u₀
    let uz : ℂ := ∑ j : Fin s, u' j * z' j
    let v_rec : Fin s → ℂ := fun j => u₀ * (z' j - uz / (γ * (1 + γ)) * u' j)
    (fun j => (v_rec j + c₀ * u' j) / u₀) = c' := by
  intro v uv z' uz v_rec
  set U2 : ℂ := ∑ j : Fin s, (u' j) ^ 2
  have hU2 : U2 = γ ^ 2 - 1 := by linear_combination -hγ
  have huz : uz = γ * uv / u₀ := by
    set α : ℂ := uv / (1 + γ)
    have h1 : ∀ j : Fin s, u' j * z' j = u₀⁻¹ * (u' j * v j + α * (u' j) ^ 2) := fun j => by
      change u' j * ((v j + α * u' j) / u₀) = _; field_simp [hu₀]
    have h2 : uz = u₀⁻¹ * (uv + α * U2) := by
      simp_rw [uz, h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    rw [h2, hU2]; simp only [α]; field_simp [hu₀, hγ1]; ring
  ext j
  have hvrec : v_rec j = v j := by
    simp only [v_rec, z', huz]; field_simp [hu₀, hγ0, hγ1]; ring
  rw [hvrec]; simp only [v]; field_simp [hu₀]; ring

lemma rank1_right_inv {s : ℕ} (c₀ u₀ : ℂ) (u' : Fin s → ℂ) (γ : ℂ)
    (hu₀ : u₀ ≠ 0) (hγ : γ ^ 2 = 1 + ∑ j : Fin s, (u' j) ^ 2)
    (hγ0 : γ ≠ 0) (hγ1 : 1 + γ ≠ 0) (z' : Fin s → ℂ) :
    let uz : ℂ := ∑ j : Fin s, u' j * z' j
    let v_rec : Fin s → ℂ := fun j => u₀ * (z' j - uz / (γ * (1 + γ)) * u' j)
    let c' : Fin s → ℂ := fun j => (v_rec j + c₀ * u' j) / u₀
    let v : Fin s → ℂ := fun j => c' j * u₀ - c₀ * u' j
    let uv : ℂ := ∑ j : Fin s, u' j * v j
    (fun j => (v j + uv / (1 + γ) * u' j) / u₀) = z' := by
  intro uz v_rec c' v uv
  set U2 : ℂ := ∑ j : Fin s, (u' j) ^ 2
  have hU2 : U2 = γ ^ 2 - 1 := by linear_combination -hγ
  have hv : v = v_rec := by
    ext j; simp only [v, c']; field_simp [hu₀]; ring
  have huv : uv = u₀ * uz / γ := by
    set β : ℂ := uz / (γ * (1 + γ))
    have h1 : ∀ j : Fin s, u' j * v_rec j = u₀ * (u' j * z' j - β * (u' j) ^ 2) := fun j => by
      change u' j * (u₀ * (z' j - β * u' j)) = _; ring
    have h2 : uv = u₀ * (uz - β * U2) := by
      simp_rw [uv, hv, h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    rw [h2, hU2]; simp only [β]; field_simp [hγ0, hγ1]; ring
  ext j
  simp only [hv, v_rec, huv]; field_simp [hu₀, hγ0, hγ1]; ring

lemma phiModel_crit {r : ℕ} {c u : Fin r → ℂ} {σ : ℂ}
    (hdσ : 1 + ∑ i : Fin r, (u i) ^ 2 = 0)
    (hdc : ∀ i : Fin r, 2 * ((∑ j : Fin r, c j * u j) * u i + c i) = 0)
    (hdu : ∀ i : Fin r, 2 * ((∑ j : Fin r, c j * u j) * c i + σ * u i) = 0) :
    let L : ℂ := ∑ j : Fin r, c j * u j
    (∃ m : Fin r, u m ≠ 0) ∧
    (∀ i : Fin r, c i = -L * u i) ∧
    σ = L ^ 2 ∧
    phiModel r c u σ = 0 := by
  intro L
  have hex : ∃ m : Fin r, u m ≠ 0 := by
    by_contra h
    have hall : ∀ m : Fin r, u m = 0 := fun m => by_contra fun hm => h ⟨m, hm⟩
    simp [hall] at hdσ
  have hci : ∀ i : Fin r, c i = -L * u i := fun i => by
    have h1 : L * u i + c i = 0 := (mul_eq_zero.mp (hdc i)).resolve_left two_ne_zero
    linear_combination h1
  obtain ⟨m, hum⟩ := hex
  have hσ : σ = L ^ 2 := by
    have h1 : L * c m + σ * u m = 0 := (mul_eq_zero.mp (hdu m)).resolve_left two_ne_zero
    rw [hci m] at h1
    have h2 : (σ - L ^ 2) * u m = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hum)
  have hval : phiModel r c u σ = 0 := by
    have hC2 : (∑ i : Fin r, (c i) ^ 2) = L ^ 2 * ∑ i : Fin r, (u i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hci i]; ring
    have hU2 : (∑ i : Fin r, (u i) ^ 2) = -1 := by linear_combination hdσ
    simp only [phiModel, hdσ, mul_zero, add_zero]
    change L ^ 2 + (∑ i : Fin r, (c i) ^ 2) = 0
    rw [hC2, hU2]; ring
  exact ⟨⟨m, hum⟩, hci, hσ, hval⟩



/-! ## Section 3: Chart transport, relative Hilbert charts, manifold structure, and normal form -/

lemma hilb2_ext {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} {Z₁ Z₂ : Hilb2Rel d E π} (h : Z₁.ideal = Z₂.ideal) : Z₁ = Z₂ := by
  cases Z₁; cases Z₂; cases h; rfl

lemma isHolGermAt_const {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    (x : E) (c : ℂ) : IsHolGermAt d E x (fun _ => c) :=
  ⟨univ, isOpen_univ, mem_univ x, mdifferentiableOn_const⟩

lemma isHolGermAt_add {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {f g : E → ℂ} (hf : IsHolGermAt d E x f) (hg : IsHolGermAt d E x g) :
    IsHolGermAt d E x (fun y => f y + g y) := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf; obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
    (hfU.mono inter_subset_left).add (hgV.mono inter_subset_right)⟩

lemma isHolGermAt_sub {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {f g : E → ℂ} (hf : IsHolGermAt d E x f) (hg : IsHolGermAt d E x g) :
    IsHolGermAt d E x (fun y => f y - g y) := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf; obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
    (hfU.mono inter_subset_left).sub (hgV.mono inter_subset_right)⟩

lemma isHolGermAt_mul {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {f g : E → ℂ} (hf : IsHolGermAt d E x f) (hg : IsHolGermAt d E x g) :
    IsHolGermAt d E x (fun y => f y * g y) := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf; obtain ⟨V, hV, hxV, hgV⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
    (hfU.mono inter_subset_left).mul (hgV.mono inter_subset_right)⟩

lemma germInIdeal_congr {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {I : Ideal (HolGerm d E x)} {f₁ f₂ : E → ℂ}
    (h1 : GermInIdeal d I f₁) (h2 : IsHolGermAt d E x f₂) (heq : f₁ =ᶠ[𝓝 x] f₂) :
    GermInIdeal d I f₂ := by
  obtain ⟨hf₁, hm⟩ := h1
  rw [germInIdeal_iff h2, ← mkGerm_congr hf₁ h2 heq]
  exact hm

lemma germInIdeal_add {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {I : Ideal (HolGerm d E x)} {f g : E → ℂ}
    (hf : GermInIdeal d I f) (hg : GermInIdeal d I g) :
    GermInIdeal d I (fun y => f y + g y) := by
  obtain ⟨h₁, m₁⟩ := hf; obtain ⟨h₂, m₂⟩ := hg
  exact ⟨isHolGermAt_add h₁ h₂, I.add_mem m₁ m₂⟩

lemma germInIdeal_const_mul {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {I : Ideal (HolGerm d E x)} (c : ℂ) {f : E → ℂ} (hf : GermInIdeal d I f) :
    GermInIdeal d I (fun y => c * f y) := by
  obtain ⟨h₁, m₁⟩ := hf
  exact ⟨isHolGermAt_mul (isHolGermAt_const x c) h₁,
    I.mul_mem_left (mkGerm (fun _ => c) (isHolGermAt_const x c)) m₁⟩

lemma eval_zero_of_germInIdeal {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} {I : Ideal (HolGerm d E x)} (hI : I ≠ ⊤) {f : E → ℂ} (hf : GermInIdeal d I f) :
    f x = 0 := by
  obtain ⟨_, hm⟩ := hf
  exact le_maxIdeal_of_ne_top hI hm

lemma support_nonempty {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (Z : Hilb2Rel d E π) : (Support Z).Nonempty := by
  by_contra h
  have hall : ∀ x : E, Module.finrank ℂ (HolGerm d E x ⧸ Z.ideal x) = 0 := fun x => by
    have hx : Z.ideal x = ⊤ := by_contra fun hne => h ⟨x, hne⟩
    rw [hx]
    have : Subsingleton (HolGerm d E x ⧸ (⊤ : Ideal (HolGerm d E x))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  have := Z.length_eq_two
  simp [hall] at this

lemma hilbProj_eq_of_mem_support {d : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {π : E → ℂ} (Z : Hilb2Rel d E π) {x : E} (hx : x ∈ Support Z) :
    hilbProj Z = π x :=
  (sub_eq_zero.mp (eval_zero_of_germInIdeal hx (Z.in_fiber.choose_spec x))).symm

/-- Local biholomorphic chart packaging on `E`. -/
structure ChartData (d : ℕ) (E : Type) [TopologicalSpace E] [ChartedSpace (CSpace d) E] where
  U : Set E
  V : Set (CSpace d)
  φ : E → CSpace d
  ψ : CSpace d → E
  open_U : IsOpen U
  open_V : IsOpen V
  maps_φ : MapsTo φ U V
  maps_ψ : MapsTo ψ V U
  left_inv : ∀ x ∈ U, ψ (φ x) = x
  right_inv : ∀ z ∈ V, φ (ψ z) = z
  hol_φ : MDifferentiableOn (cModel d) (cModel d) φ U
  hol_ψ : MDifferentiableOn (cModel d) (cModel d) ψ V

namespace ChartData

variable {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]

noncomputable def extract {U : Set E} {V : Set (CSpace d)} {φ : E → CSpace d}
    (h : IsLocalBiholomorphism d U V φ) : ChartData d E :=
  ⟨U, V, φ, h.2.2.2.2.choose, h.1, h.2.1, h.2.2.1.mapsTo,
    h.2.2.2.2.choose_spec.1, h.2.2.2.2.choose_spec.2.1,
    h.2.2.2.2.choose_spec.2.2.1, h.2.2.2.1, h.2.2.2.2.choose_spec.2.2.2⟩

def restrictOpen (C : ChartData d E) {V' : Set (CSpace d)} (hV' : IsOpen V') (hsub : V' ⊆ C.V) :
    ChartData d E where
  U := C.U ∩ C.φ ⁻¹' V'
  V := V'
  φ := C.φ
  ψ := C.ψ
  open_U := C.hol_φ.continuousOn.isOpen_inter_preimage C.open_U hV'
  open_V := hV'
  maps_φ := fun _ hx => hx.2
  maps_ψ := fun z hz => ⟨C.maps_ψ (hsub hz), by
    show C.φ (C.ψ z) ∈ V'; rw [C.right_inv z (hsub hz)]; exact hz⟩
  left_inv := fun x hx => C.left_inv x hx.1
  right_inv := fun z hz => C.right_inv z (hsub hz)
  hol_φ := C.hol_φ.mono inter_subset_left
  hol_ψ := C.hol_ψ.mono hsub

lemma tendsto_ψ (C : ChartData d E) {x : E} (hx : x ∈ C.U) :
    Tendsto C.ψ (𝓝 (C.φ x)) (𝓝 x) := by
  have hc : ContinuousAt C.ψ (C.φ x) :=
    (C.hol_ψ.continuousOn (C.φ x) (C.maps_φ hx)).continuousAt (C.open_V.mem_nhds (C.maps_φ hx))
  change Tendsto C.ψ _ _ at hc; rwa [C.left_inv x hx] at hc

lemma tendsto_φ (C : ChartData d E) {x : E} (hx : x ∈ C.U) :
    Tendsto C.φ (𝓝 x) (𝓝 (C.φ x)) :=
  (C.hol_φ.continuousOn x hx).continuousAt (C.open_U.mem_nhds hx)

lemma hol_coord (C : ChartData d E) (k : Fin d) :
    MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) (fun y => C.φ y k) C.U :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
    k).differentiable.mdifferentiable).comp_mdifferentiableOn C.hol_φ

lemma comp_ψ_diff (C : ChartData d E) {W : Set E} {f : E → ℂ}
    (hf : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) f W) :
    DifferentiableOn ℂ (f ∘ C.ψ) (C.V ∩ C.ψ ⁻¹' W) := by
  rw [← mdifferentiableOn_iff_differentiableOn]
  exact hf.comp (C.hol_ψ.mono inter_subset_left) fun _ hz => hz.2

lemma pushGerm_hol (C : ChartData d E) {x : E} (hx : x ∈ C.U) {f : E → ℂ}
    (hf : IsHolGermAt d E x f) : IsHolGermAt d (CSpace d) (C.φ x) (f ∘ C.ψ) := by
  obtain ⟨W, hW, hxW, hfW⟩ := hf
  exact ⟨C.V ∩ C.ψ ⁻¹' W, C.hol_ψ.continuousOn.isOpen_inter_preimage C.open_V hW,
    ⟨C.maps_φ hx, by show C.ψ (C.φ x) ∈ W; rwa [C.left_inv x hx]⟩,
    hfW.comp (C.hol_ψ.mono inter_subset_left) fun _ hz => hz.2⟩

lemma pullGerm_hol (C : ChartData d E) {x : E} (hx : x ∈ C.U) {F : CSpace d → ℂ}
    (hF : IsHolGermAt d (CSpace d) (C.φ x) F) : IsHolGermAt d E x (F ∘ C.φ) := by
  obtain ⟨Ω, hΩ, hzΩ, hFΩ⟩ := hF
  exact ⟨C.U ∩ C.φ ⁻¹' Ω, C.hol_φ.continuousOn.isOpen_inter_preimage C.open_U hΩ,
    ⟨hx, hzΩ⟩, hFΩ.comp (C.hol_φ.mono inter_subset_left) fun _ hy => hy.2⟩

noncomputable def germEquiv (C : ChartData d E) {x : E} (hx : x ∈ C.U) :
    HolGerm d E x ≃ₐ[ℂ] HolGerm d (CSpace d) (C.φ x) where
  toFun g := mkGerm (Classical.choose g.2 ∘ C.ψ) (C.pushGerm_hol hx (Classical.choose_spec g.2).1)
  invFun G := mkGerm (Classical.choose G.2 ∘ C.φ) (C.pullGerm_hol hx (Classical.choose_spec G.2).1)
  left_inv g := by
    apply Subtype.ext
    set f := Classical.choose g.2
    have ef : (f : Filter.Germ (𝓝 x) ℂ) = g.1 := (Classical.choose_spec g.2).2
    let G := mkGerm (f ∘ C.ψ) (C.pushGerm_hol hx (Classical.choose_spec g.2).1)
    have eF := Filter.Germ.coe_eq.mp (Classical.choose_spec G.2).2
    rw [← ef]; apply Filter.Germ.coe_eq.mpr
    filter_upwards [(C.tendsto_φ hx).eventually eF, C.open_U.mem_nhds hx] with y hy hyU
    exact hy.trans (congrArg f (C.left_inv y hyU))
  right_inv G := by
    apply Subtype.ext
    set F := Classical.choose G.2
    have eF : (F : Filter.Germ (𝓝 (C.φ x)) ℂ) = G.1 := (Classical.choose_spec G.2).2
    let g := mkGerm (F ∘ C.φ) (C.pullGerm_hol hx (Classical.choose_spec G.2).1)
    have ef := Filter.Germ.coe_eq.mp (Classical.choose_spec g.2).2
    rw [← eF]; apply Filter.Germ.coe_eq.mpr
    filter_upwards [(C.tendsto_ψ hx).eventually ef, C.open_V.mem_nhds (C.maps_φ hx)] with z hz hzV
    exact hz.trans (congrArg F (C.right_inv z hzV))
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    have hev : Classical.choose (g₁ * g₂).2 =ᶠ[𝓝 x]
        Classical.choose g₁.2 * Classical.choose g₂.2 :=
      Filter.Germ.coe_eq.mp (by
        rw [(Classical.choose_spec (g₁ * g₂).2).2, Filter.Germ.coe_mul,
          (Classical.choose_spec g₁.2).2, (Classical.choose_spec g₂.2).2]; rfl)
    exact Filter.Germ.coe_eq.mpr ((C.tendsto_ψ hx).eventually hev)
  map_add' g₁ g₂ := by
    apply Subtype.ext
    have hev : Classical.choose (g₁ + g₂).2 =ᶠ[𝓝 x]
        Classical.choose g₁.2 + Classical.choose g₂.2 :=
      Filter.Germ.coe_eq.mp (by
        rw [(Classical.choose_spec (g₁ + g₂).2).2, Filter.Germ.coe_add,
          (Classical.choose_spec g₁.2).2, (Classical.choose_spec g₂.2).2]; rfl)
    exact Filter.Germ.coe_eq.mpr ((C.tendsto_ψ hx).eventually hev)
  commutes' c := by
    apply Subtype.ext
    have ec := Filter.Germ.coe_eq.mp
      (Classical.choose_spec (algebraMap ℂ (HolGerm d E x) c).2).2
    exact Filter.Germ.coe_eq.mpr ((C.tendsto_ψ hx).eventually ec)

lemma germEquiv_mkGerm (C : ChartData d E) {x : E} (hx : x ∈ C.U) {f : E → ℂ}
    (hf : IsHolGermAt d E x f) :
    C.germEquiv hx (mkGerm f hf) = mkGerm (f ∘ C.ψ) (C.pushGerm_hol hx hf) := by
  apply Subtype.ext
  have ef := Filter.Germ.coe_eq.mp (Classical.choose_spec (mkGerm f hf).2).2
  exact Filter.Germ.coe_eq.mpr ((C.tendsto_ψ hx).eventually ef)

noncomputable def doubleIdeal (C : ChartData d E) {x : E} (hx : x ∈ C.U) (v : CSpace d) :
    Ideal (HolGerm d E x) :=
  Ideal.comap (C.germEquiv hx).toRingHom (doubleIdealCoord d (C.φ x) v)

lemma germIn_doubleIdeal_iff (C : ChartData d E) {x : E} (hx : x ∈ C.U) (v : CSpace d)
    {f : E → ℂ} (hf : IsHolGermAt d E x f) :
    GermInIdeal d (C.doubleIdeal hx v) f ↔
      f x = 0 ∧ fderiv ℂ (f ∘ C.ψ) (C.φ x) v = 0 := by
  rw [germInIdeal_iff hf]
  change C.germEquiv hx (mkGerm f hf) ∈ doubleIdealCoord d (C.φ x) v ↔ _
  rw [C.germEquiv_mkGerm hx hf]
  change (f ∘ C.ψ) (C.φ x) = 0 ∧
    derivLinearMap d (C.φ x) (mkGerm (f ∘ C.ψ) (C.pushGerm_hol hx hf)) v = 0 ↔ _
  rw [Function.comp_apply, C.left_inv x hx, derivLinearMap_mkGerm]

lemma doubleIdeal_smul (C : ChartData d E) {x : E} (hx : x ∈ C.U) {c : ℂ} (hc : c ≠ 0)
    (v : CSpace d) : C.doubleIdeal hx (c • v) = C.doubleIdeal hx v := by
  ext g
  change evalAlgHom _ _ _ (C.germEquiv hx g) = 0 ∧
      derivLinearMap d (C.φ x) (C.germEquiv hx g) (c • v) = 0 ↔
    evalAlgHom _ _ _ (C.germEquiv hx g) = 0 ∧
      derivLinearMap d (C.φ x) (C.germEquiv hx g) v = 0
  simp [map_smul, smul_eq_mul, hc]

private lemma equivQuotComap {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (e : R ≃ₐ[ℂ] S) (J : Ideal S) :
    Nonempty ((R ⧸ Ideal.comap e.toRingHom J) ≃ₗ[ℂ] (S ⧸ J)) := by
  let I : Ideal R := Ideal.comap e.toRingHom J
  let f : R →ₗ[ℂ] (S ⧸ J) := (Ideal.Quotient.mkₐ ℂ J).toLinearMap.comp e.toLinearMap
  let q : (R ⧸ I) →ₗ[ℂ] (S ⧸ J) :=
    Submodule.liftQ (I.restrictScalars ℂ) f fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr hr
  refine ⟨LinearEquiv.ofBijective q ⟨fun a b hab => ?_, fun b => ?_⟩⟩
  · obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.mpr ?_
    change e (ra - rb) ∈ J
    rw [map_sub]; exact Ideal.Quotient.eq.mp hab
  · obtain ⟨sb, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨Ideal.Quotient.mk I (e.symm sb), ?_⟩
    change Ideal.Quotient.mk J (e (e.symm sb)) = Ideal.Quotient.mk J sb
    rw [e.apply_symm_apply]

lemma doubleIdeal_finrank (C : ChartData d E) {x : E} (hx : x ∈ C.U) {v : CSpace d}
    (hv : v ≠ 0) :
    Module.Finite ℂ (HolGerm d E x ⧸ C.doubleIdeal hx v) ∧
      Module.finrank ℂ (HolGerm d E x ⧸ C.doubleIdeal hx v) = 2 := by
  obtain ⟨eqv⟩ := equivQuotComap (C.germEquiv hx) (doubleIdealCoord d (C.φ x) v)
  obtain ⟨_, hfr⟩ := finrank_quot_doubleIdealCoord (C.φ x) hv
  exact ⟨Module.Finite.equiv eqv.symm, eqv.finrank_eq.trans hfr⟩

lemma doubleIdeal_ne_top (C : ChartData d E) {x : E} (hx : x ∈ C.U) {v : CSpace d}
    (hv : v ≠ 0) : C.doubleIdeal hx v ≠ ⊤ := fun htop => by
  have hfr := (C.doubleIdeal_finrank hx hv).2
  rw [htop] at hfr
  have : Subsingleton (HolGerm d E x ⧸ (⊤ : Ideal (HolGerm d E x))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  simp [Module.finrank_zero_of_subsingleton] at hfr

lemma eq_doubleIdeal_of_finrank_two (C : ChartData d E) {x : E} (hx : x ∈ C.U)
    {I : Ideal (HolGerm d E x)} [Module.Finite ℂ (HolGerm d E x ⧸ I)]
    (h2 : Module.finrank ℂ (HolGerm d E x ⧸ I) = 2) :
    ∃ v : CSpace d, v ≠ 0 ∧ I = C.doubleIdeal hx v := by
  obtain ⟨eqv⟩ := equivQuotComap (C.germEquiv hx).symm I
  have : Module.Finite ℂ (HolGerm d (CSpace d) (C.φ x) ⧸
      Ideal.comap (C.germEquiv hx).symm.toRingHom I) := Module.Finite.equiv eqv.symm
  have hJ2 : Module.finrank ℂ (HolGerm d (CSpace d) (C.φ x) ⧸
      Ideal.comap (C.germEquiv hx).symm.toRingHom I) = 2 := eqv.finrank_eq.trans h2
  obtain ⟨v, hv, hJv⟩ := eq_doubleIdealCoord_of_finrank_two (@hol_contDiffOn d) hJ2
  refine ⟨v, hv, Submodule.ext fun g => ?_⟩
  change g ∈ I ↔ C.germEquiv hx g ∈ doubleIdealCoord d (C.φ x) v
  rw [← hJv]
  change g ∈ I ↔ (C.germEquiv hx).symm (C.germEquiv hx g) ∈ I
  rw [(C.germEquiv hx).symm_apply_apply]

lemma fderiv_coord_ψ (C : ChartData d E) {z : CSpace d} (hz : z ∈ C.V) (k : Fin d) :
    fderiv ℂ ((fun y => C.φ y k) ∘ C.ψ) z =
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k := by
  have hev : ((fun y => C.φ y k) ∘ C.ψ) =ᶠ[𝓝 z] fun w : CSpace d => w k := by
    filter_upwards [C.open_V.mem_nhds hz] with w hw
    simp [C.right_inv w hw]
  exact hev.fderiv_eq.trans
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k).hasFDerivAt.fderiv

end ChartData

/-! ### 3.2 Submersion charts and explicit constructors for `Hilb2Rel` -/

noncomputable def manifoldChartAt (d : ℕ) (E : Type) [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] [IsManifold (cModel d) ∞ E] (x : E) : ChartData d E :=
  let e := chartAt (CSpace d) x
  { U := e.source
    V := e.target
    φ := e
    ψ := e.symm
    open_U := e.open_source
    open_V := e.open_target
    maps_φ := e.mapsTo
    maps_ψ := e.mapsTo_symm
    left_inv := fun _ hy => e.left_inv hy
    right_inv := fun _ hz => e.right_inv hz
    hol_φ := (contMDiffOn_chart (I := cModel d) (n := ∞) (x := x)).mdifferentiableOn (by simp)
    hol_ψ := (contMDiffOn_chart_symm (I := cModel d) (n := ∞) (x := x)).mdifferentiableOn (by simp) }

lemma exists_submersion_chart {d : ℕ} (hd : 1 ≤ d) {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] [IsManifold (cModel d) ∞ E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    {q : E} (hreg : ¬ IsCriticalPoint d π q) {U_amb : Set E} (hU_amb : IsOpen U_amb)
    (hq : q ∈ U_amb) :
    ∃ (C : ChartData d E) (r : ℝ), 0 < r ∧ C.V = ball 0 r ∧ C.U ⊆ U_amb ∧
      q ∈ C.U ∧ C.φ q = 0 ∧ ∀ x ∈ C.U, π x = π q + C.φ x ⟨0, by omega⟩ := by
  let i0 : Fin d := ⟨0, by omega⟩
  let M₀ := manifoldChartAt d E q
  let C₀ := M₀.restrictOpen
    (M₀.hol_ψ.continuousOn.isOpen_inter_preimage M₀.open_V hU_amb) inter_subset_left
  have hqC₀ : q ∈ C₀.U :=
    ⟨by exact mem_chart_source (CSpace d) q,
      ⟨by exact (chartAt (CSpace d) q).mapsTo (mem_chart_source (CSpace d) q),
        by show (chartAt (CSpace d) q).symm ((chartAt (CSpace d) q) q) ∈ U_amb
           rwa [(chartAt (CSpace d) q).left_inv (mem_chart_source (CSpace d) q)]⟩⟩
  set z₀ : CSpace d := C₀.φ q
  have hz₀ : z₀ ∈ C₀.V := C₀.maps_φ hqC₀
  let P : CSpace d → ℂ := π ∘ C₀.ψ
  have hP_diff : DifferentiableOn ℂ P C₀.V := by
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact hπ.comp_mdifferentiableOn C₀.hol_ψ
  have hP_smooth : ContDiffOn ℂ ∞ P C₀.V := hol_contDiffOn C₀.open_V hP_diff
  have hPz₀ : P z₀ = π q := by simp [P, z₀, C₀.left_inv q hqC₀]
  have hdP_ne : fderiv ℂ P z₀ ≠ 0 := by
    intro h0; apply hreg
    have hcomp : π =ᶠ[𝓝 q] P ∘ C₀.φ := by
      filter_upwards [C₀.open_U.mem_nhds hqC₀] with x hx
      simp [P, C₀.left_inv x hx]
    have hm1 : MDifferentiableAt (cModel d) (cModel d) C₀.φ q :=
      (C₀.hol_φ q hqC₀).mdifferentiableAt (C₀.open_U.mem_nhds hqC₀)
    have hd2 : DifferentiableAt ℂ P z₀ :=
      (hP_diff z₀ hz₀).differentiableAt (C₀.open_V.mem_nhds hz₀)
    have hm2 : MDifferentiableAt (cModel d) 𝓘(ℂ, ℂ) P z₀ := hd2.mdifferentiableAt
    have hmfP : mfderiv (cModel d) 𝓘(ℂ, ℂ) P (C₀.φ q) = 0 :=
      hd2.hasFDerivAt.hasMFDerivAt.mfderiv.trans h0
    have hmfComp : mfderiv (cModel d) 𝓘(ℂ, ℂ) (P ∘ C₀.φ) q = 0 :=
      (mfderiv_comp (I := cModel d) (I' := cModel d) (I'' := 𝓘(ℂ, ℂ)) q hm2 hm1).trans
        ((congrArg (fun L => L.comp (mfderiv (cModel d) (cModel d) C₀.φ q)) hmfP).trans
          (ContinuousLinearMap.zero_comp _))
    exact hcomp.mfderiv_eq.trans hmfComp
  obtain ⟨j, hj⟩ : ∃ j : Fin d, fderiv ℂ P z₀ (Pi.single j 1) ≠ 0 := by
    by_contra hall; apply hdP_ne; ext v
    have hv : v = ∑ i : Fin d, v i • (Pi.single i (1 : ℂ) : CSpace d) := by
      ext l; simp [Pi.single_apply]
    rw [hv, map_sum]; simp only [map_smul, smul_eq_mul, zero_apply]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (by_contra fun hi => hall ⟨i, hi⟩)
  let sw : Fin d ≃ Fin d := Equiv.swap i0 j
  let Φ : CSpace d → CSpace d := fun z i =>
    if i = i0 then P z - π q else z (sw i) - z₀ (sw i)
  have hΦ0 : Φ z₀ = 0 := by ext i; by_cases h : i = i0 <;> simp [Φ, h, hPz₀]
  have hΦ_smooth : ContDiffOn ℂ ∞ Φ C₀.V := contDiffOn_pi.mpr fun i => by
    by_cases h : i = i0
    · simp only [Φ, h, ↓reduceIte]; exact hP_smooth.sub contDiffOn_const
    · simp only [Φ, h, ↓reduceIte]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
        (sw i)).contDiff.contDiffOn.sub contDiffOn_const
  let L : CSpace d →L[ℂ] CSpace d :=
    ContinuousLinearMap.pi fun i =>
      if i = i0 then fderiv ℂ P z₀
      else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (sw i)
  have hΦ_fderiv : HasFDerivAt Φ L z₀ := hasFDerivAt_pi.mpr fun i => by
    change HasFDerivAt (fun z => if i = i0 then P z - π q else z (sw i) - z₀ (sw i))
      (if i = i0 then fderiv ℂ P z₀
        else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (sw i)) z₀
    by_cases h : i = i0
    · simp only [h, ↓reduceIte]
      exact ((hP_diff z₀ hz₀).differentiableAt (C₀.open_V.mem_nhds hz₀)).hasFDerivAt.sub_const _
    · simp only [h, ↓reduceIte]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
        (sw i)).hasFDerivAt.sub_const _
  have hL_inj : Function.Injective L := by
    intro v w hvw
    have hsub : L (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hcoord : ∀ k : Fin d, k ≠ j → (v - w) k = 0 := fun k hk => by
      have hne : sw k ≠ i0 := fun he => hk (by simpa [sw] using Equiv.swap_apply_eq_iff.mp he)
      simpa [L, hne, sw] using congrFun hsub (sw k)
    have hsingle : v - w = (v - w) j • (Pi.single j (1 : ℂ) : CSpace d) := by
      ext k; by_cases hk : k = j
      · subst hk; simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hk, smul_zero, hcoord k hk]
    have h0 := congrFun hsub i0
    simp only [L, ContinuousLinearMap.pi_apply, ↓reduceIte, Pi.zero_apply] at h0
    rw [hsingle, map_smul, smul_eq_mul] at h0
    exact sub_eq_zero.mp (by rw [hsingle, (mul_eq_zero.mp h0).resolve_right hj, zero_smul])
  let Le : CSpace d ≃L[ℂ] CSpace d :=
    (LinearEquiv.ofBijective L.toLinearMap
      ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
  have hΦ_ca : ContDiffAt ℂ ∞ Φ z₀ := hΦ_smooth.contDiffAt (C₀.open_V.mem_nhds hz₀)
  have hΦ_fd' : HasFDerivAt Φ (Le : CSpace d →L[ℂ] CSpace d) z₀ := hΦ_fderiv
  have hne0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  let eΦ := hΦ_ca.toOpenPartialHomeomorph Φ hΦ_fd' hne0
  have hz₀_src : z₀ ∈ eΦ.source := hΦ_ca.mem_toOpenPartialHomeomorph_source hΦ_fd' hne0
  have hinv_ca : ContDiffAt ℂ 1 eΦ.symm 0 := by
    have hli : ContDiffAt ℂ ∞ (hΦ_ca.localInverse hΦ_fd' hne0) (Φ z₀) :=
      hΦ_ca.to_localInverse (hf' := hΦ_fd') (hn := hne0)
    rw [hΦ0] at hli
    exact hli.of_le (by simp)
  have hev_inv : ∀ᶠ w in 𝓝 (0 : CSpace d), ContDiffAt ℂ 1 eΦ.symm w :=
    hinv_ca.eventually (by simp)
  have hev_tgt : ∀ᶠ w in 𝓝 (0 : CSpace d),
      w ∈ eΦ.target ∧ eΦ.symm w ∈ C₀.V ∩ eΦ.source := by
    have ho : IsOpen (eΦ.target ∩ eΦ.symm ⁻¹' (C₀.V ∩ eΦ.source)) :=
      eΦ.continuousOn_symm.isOpen_inter_preimage eΦ.open_target (C₀.open_V.inter eΦ.open_source)
    refine ho.mem_nhds ⟨hΦ0 ▸ eΦ.mapsTo hz₀_src, ?_⟩
    have hsym0 : eΦ.symm 0 = z₀ := by rw [← hΦ0]; exact eΦ.left_inv hz₀_src
    show eΦ.symm 0 ∈ C₀.V ∩ eΦ.source; rw [hsym0]; exact ⟨hz₀, hz₀_src⟩
  obtain ⟨r, hr, hr_all⟩ := Metric.eventually_nhds_iff_ball.mp (hev_tgt.and hev_inv)
  let V' : Set (CSpace d) := (C₀.V ∩ eΦ.source) ∩ Φ ⁻¹' ball 0 r
  have hV'_open : IsOpen V' :=
    (eΦ.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (C₀.open_V.inter eΦ.open_source) isOpen_ball
  have hsymm_diff : DifferentiableOn ℂ eΦ.symm (ball 0 r) := fun w hw =>
    ((hr_all w hw).2.differentiableAt (by simp)).differentiableWithinAt
  let C : ChartData d E :=
    { U := C₀.U ∩ C₀.φ ⁻¹' V'
      V := ball 0 r
      φ := Φ ∘ C₀.φ
      ψ := C₀.ψ ∘ eΦ.symm
      open_U := C₀.hol_φ.continuousOn.isOpen_inter_preimage C₀.open_U hV'_open
      open_V := isOpen_ball
      maps_φ := fun _ hx => hx.2.2
      maps_ψ := fun w hw => by
        obtain ⟨⟨hwt, hws⟩, _⟩ := hr_all w hw
        refine ⟨C₀.maps_ψ hws.1, ?_⟩
        show C₀.φ (C₀.ψ (eΦ.symm w)) ∈ V'; rw [C₀.right_inv _ hws.1]
        exact ⟨hws, by change eΦ (eΦ.symm w) ∈ ball 0 r; rwa [eΦ.right_inv hwt]⟩
      left_inv := fun x hx => by
        change C₀.ψ (eΦ.symm (eΦ (C₀.φ x))) = x
        rw [eΦ.left_inv hx.2.1.2, C₀.left_inv x hx.1]
      right_inv := fun w hw => by
        obtain ⟨⟨hwt, hws⟩, _⟩ := hr_all w hw
        change eΦ (C₀.φ (C₀.ψ (eΦ.symm w))) = w
        rw [C₀.right_inv _ hws.1, eΦ.right_inv hwt]
      hol_φ := (mdifferentiableOn_iff_differentiableOn.mpr
          ((hΦ_smooth.differentiableOn (by simp)).mono fun _ hz => hz.1.1)).comp
          (C₀.hol_φ.mono inter_subset_left) fun _ hx => hx.2
      hol_ψ := C₀.hol_ψ.comp (mdifferentiableOn_iff_differentiableOn.mpr hsymm_diff)
          fun w hw => (hr_all w hw).1.2.1 }
  refine ⟨C, r, hr, rfl, ?_,
    ⟨hqC₀, ⟨hz₀, hz₀_src⟩, by change Φ z₀ ∈ ball 0 r; rw [hΦ0]; exact mem_ball_self hr⟩,
    hΦ0, ?_⟩
  · intro x hx
    have hxs : x ∈ (chartAt (CSpace d) q).source := hx.1.1
    have hxu : (chartAt (CSpace d) q).symm ((chartAt (CSpace d) q) x) ∈ U_amb := hx.1.2.2
    rwa [(chartAt (CSpace d) q).left_inv hxs] at hxu
  · intro x hx
    change π x = π q + Φ (C₀.φ x) i0
    simp only [Φ, ↓reduceIte, P, Function.comp_apply, C₀.left_inv x hx.1]; ring

noncomputable def mkTwoPt {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (x₁ x₂ : E) (hne : x₁ ≠ x₂) (hπeq : π x₁ = π x₂) : Hilb2Rel d E π := by
  classical
  refine
    { ideal := fun x => if x = x₁ ∨ x = x₂ then maxIdeal d E x else ⊤
      finite_support := (({x₁, x₂} : Set E).toFinite).subset fun x hx => by
        change (if x = x₁ ∨ x = x₂ then maxIdeal d E x else ⊤) ≠ ⊤ at hx
        by_contra hnot
        have : ¬ (x = x₁ ∨ x = x₂) := fun h => hnot (by simpa using h)
        simp [this] at hx
      module_finite := fun x => by
        by_cases h : x = x₁ ∨ x = x₂
        · rw [if_pos h]; exact (finrank_quot_maxIdeal d E x).1
        · rw [if_neg h]
          have : Subsingleton (HolGerm d E x ⧸ (⊤ : Ideal (HolGerm d E x))) :=
            Ideal.Quotient.subsingleton_iff.mpr rfl
          infer_instance
      length_eq_two := ?_
      in_fiber := ⟨π x₁, fun x => ?_⟩ }
  · have hfn : (fun x : E => Module.finrank ℂ
        (HolGerm d E x ⧸ (if x = x₁ ∨ x = x₂ then maxIdeal d E x else ⊤))) =
        fun x : E => if x = x₁ ∨ x = x₂ then 1 else 0 := by
      ext x; by_cases h : x = x₁ ∨ x = x₂
      · rw [if_pos h, if_pos h]; exact (finrank_quot_maxIdeal d E x).2
      · rw [if_neg h, if_neg h]
        have : Subsingleton (HolGerm d E x ⧸ (⊤ : Ideal (HolGerm d E x))) :=
          Ideal.Quotient.subsingleton_iff.mpr rfl
        exact Module.finrank_zero_of_subsingleton
    rw [hfn, finsum_eq_sum_of_support_subset _ (s := {x₁, x₂})]
    · rw [Finset.sum_pair hne]; simp
    · intro x hx; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, Decidable.not_not] at hx
      simpa using hx
  · refine ⟨⟨univ, isOpen_univ, mem_univ x, hπ.mdifferentiableOn.sub mdifferentiableOn_const⟩, ?_⟩
    by_cases h : x = x₁ ∨ x = x₂
    · rw [if_pos h]
      rcases h with rfl | rfl
      · change π x - π x = 0; ring
      · change π x - π x₁ = 0; rw [hπeq]; ring
    · rw [if_neg h]; trivial

lemma mkTwoPt_eq_of_set {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    {x₁ x₂ y₁ y₂ : E} (h1 : x₁ ≠ x₂) (p1 : π x₁ = π x₂) (h2 : y₁ ≠ y₂) (p2 : π y₁ = π y₂)
    (hiff : ∀ x : E, x = x₁ ∨ x = x₂ ↔ x = y₁ ∨ x = y₂) :
    mkTwoPt hπ x₁ x₂ h1 p1 = mkTwoPt hπ y₁ y₂ h2 p2 :=
  hilb2_ext (funext fun x => by
    dsimp only [mkTwoPt]
    by_cases h : x = x₁ ∨ x = x₂
    · rw [if_pos h, if_pos ((hiff x).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((hiff x).mpr h'))])

lemma mkTwoPt_comm {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    {x₁ x₂ : E} (hne : x₁ ≠ x₂) (hπeq : π x₁ = π x₂) :
    mkTwoPt hπ x₁ x₂ hne hπeq = mkTwoPt hπ x₂ x₁ hne.symm hπeq.symm :=
  mkTwoPt_eq_of_set hπ hne hπeq hne.symm hπeq.symm fun _ => or_comm

lemma support_mkTwoPt {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    {x₁ x₂ : E} (hne : x₁ ≠ x₂) (hπeq : π x₁ = π x₂) :
    Support (mkTwoPt hπ x₁ x₂ hne hπeq) = {x₁, x₂} := by
  have hmne : ∀ x : E, maxIdeal d E x ≠ ⊤ := fun x ht => by
    have h1 := (finrank_quot_maxIdeal d E x).2
    rw [ht] at h1
    have : Subsingleton (HolGerm d E x ⧸ (⊤ : Ideal (HolGerm d E x))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    simp [Module.finrank_zero_of_subsingleton] at h1
  ext x
  change (mkTwoPt hπ x₁ x₂ hne hπeq).ideal x ≠ ⊤ ↔ x = x₁ ∨ x = x₂
  dsimp only [mkTwoPt]
  by_cases h : x = x₁ ∨ x = x₂
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => hmne x⟩
  · rw [if_neg h]; exact ⟨fun hn => absurd rfl hn, fun h' => absurd h' h⟩

lemma modEqLinear_mkTwoPt {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    {x₁ x₂ : E} (hne : x₁ ≠ x₂) (hπeq : π x₁ = π x₂)
    {g f : E → ℂ} {a b : ℂ}
    (hg₁ : IsHolGermAt d E x₁ g) (hg₂ : IsHolGermAt d E x₂ g)
    (hf₁ : IsHolGermAt d E x₁ f) (hf₂ : IsHolGermAt d E x₂ f) :
    ModEqLinear (mkTwoPt hπ x₁ x₂ hne hπeq) g f a b ↔
      f x₁ = a + b * g x₁ ∧ f x₂ = a + b * g x₂ := by
  rw [ModEqLinear, support_mkTwoPt]
  have hiff : ∀ (x : E), x = x₁ ∨ x = x₂ → IsHolGermAt d E x g → IsHolGermAt d E x f →
      (GermInIdeal d ((mkTwoPt hπ x₁ x₂ hne hπeq).ideal x) (fun y => f y - a - b * g y) ↔
        f x = a + b * g x) := fun x hx hgx hfx => by
    have hlin : IsHolGermAt d E x (fun y => f y - a - b * g y) :=
      isHolGermAt_sub (isHolGermAt_sub hfx (isHolGermAt_const x a))
        (isHolGermAt_mul (isHolGermAt_const x b) hgx)
    rw [germInIdeal_iff hlin]
    dsimp only [mkTwoPt]; rw [if_pos hx]
    change f x - a - b * g x = 0 ↔ f x = a + b * g x
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  exact ⟨fun H => ⟨(hiff x₁ (Or.inl rfl) hg₁ hf₁).mp (H x₁ (by simp)),
      (hiff x₂ (Or.inr rfl) hg₂ hf₂).mp (H x₂ (by simp))⟩,
    fun ⟨h1, h2⟩ x hx => hx.elim (fun e => e ▸ (hiff x₁ (Or.inl rfl) hg₁ hf₁).mpr h1)
      (fun e => e ▸ (hiff x₂ (Or.inr rfl) hg₂ hf₂).mpr h2)⟩

noncomputable def mkDoublePt {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) {x₀ : E} (hx₀ : x₀ ∈ C.U) {v : CSpace d} (hv : v ≠ 0)
    (hπv : fderiv ℂ (π ∘ C.ψ) (C.φ x₀) v = 0) : Hilb2Rel d E π := by
  classical
  refine
    { ideal := fun x => if h : x = x₀ then h ▸ C.doubleIdeal hx₀ v else ⊤
      finite_support := (finite_singleton x₀).subset fun x hx => by
        by_contra hne
        have hne' : x ≠ x₀ := hne
        change (if h : x = x₀ then h ▸ C.doubleIdeal hx₀ v else ⊤) ≠ ⊤ at hx
        rw [dif_neg hne'] at hx; exact hx rfl
      module_finite := fun x => by
        by_cases h : x = x₀
        · subst h; rw [dif_pos rfl]; exact (C.doubleIdeal_finrank hx₀ hv).1
        · rw [dif_neg h]
          have : Subsingleton (HolGerm d E x ⧸ (⊤ : Ideal (HolGerm d E x))) :=
            Ideal.Quotient.subsingleton_iff.mpr rfl
          infer_instance
      length_eq_two := ?_
      in_fiber := ⟨π x₀, fun x => ?_⟩ }
  · have hfn : (fun x : E => Module.finrank ℂ
        (HolGerm d E x ⧸ (if h : x = x₀ then h ▸ C.doubleIdeal hx₀ v else ⊤))) =
        fun x : E => if x = x₀ then 2 else 0 := by
      ext x; by_cases h : x = x₀
      · subst h; rw [dif_pos rfl, if_pos rfl]; exact (C.doubleIdeal_finrank hx₀ hv).2
      · rw [dif_neg h, if_neg h]
        have : Subsingleton (HolGerm d E x ⧸ (⊤ : Ideal (HolGerm d E x))) :=
          Ideal.Quotient.subsingleton_iff.mpr rfl
        exact Module.finrank_zero_of_subsingleton
    rw [hfn, finsum_eq_single _ x₀ (fun x hx => if_neg hx), if_pos rfl]
  · by_cases h : x = x₀
    · subst h; rw [dif_pos rfl]
      have hgh : IsHolGermAt d E x (fun y => π y - π x) :=
        ⟨univ, isOpen_univ, mem_univ x, hπ.mdifferentiableOn.sub mdifferentiableOn_const⟩
      rw [C.germIn_doubleIdeal_iff hx₀ v hgh]
      refine ⟨sub_self _, ?_⟩
      have hd : DifferentiableAt ℂ (π ∘ C.ψ) (C.φ x) :=
        ((C.comp_ψ_diff (W := univ) hπ.mdifferentiableOn) (C.φ x)
          ⟨C.maps_φ hx₀, show C.ψ (C.φ x) ∈ univ from mem_univ _⟩).differentiableAt
          (Filter.mem_of_superset (C.open_V.mem_nhds (C.maps_φ hx₀))
            fun z hz => ⟨hz, show C.ψ z ∈ univ from mem_univ _⟩)
      exact congrArg (fun L : CSpace d →L[ℂ] ℂ => L v) (hd.hasFDerivAt.sub_const (π x)).fderiv
        |>.trans hπv
    · rw [dif_neg h]
      exact ⟨⟨univ, isOpen_univ, mem_univ x, hπ.mdifferentiableOn.sub mdifferentiableOn_const⟩,
        trivial⟩

lemma support_mkDoublePt {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) {x₀ : E} (hx₀ : x₀ ∈ C.U) {v : CSpace d} (hv : v ≠ 0)
    (hπv : fderiv ℂ (π ∘ C.ψ) (C.φ x₀) v = 0) :
    Support (mkDoublePt hπ C hx₀ hv hπv) = {x₀} := by
  ext x
  change (mkDoublePt hπ C hx₀ hv hπv).ideal x ≠ ⊤ ↔ x = x₀
  dsimp only [mkDoublePt]
  by_cases h : x = x₀
  · subst h; rw [dif_pos rfl]; exact ⟨fun _ => rfl, fun _ => C.doubleIdeal_ne_top hx₀ hv⟩
  · rw [dif_neg h]; exact ⟨fun hn => absurd rfl hn, fun hx => absurd hx h⟩

lemma modEqLinear_mkDoublePt {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) {x₀ : E} (hx₀ : x₀ ∈ C.U) {v : CSpace d} (hv : v ≠ 0)
    (hπv : fderiv ℂ (π ∘ C.ψ) (C.φ x₀) v = 0)
    {g f : E → ℂ} {a b : ℂ} (hg : IsHolGermAt d E x₀ g) (hf : IsHolGermAt d E x₀ f) :
    ModEqLinear (mkDoublePt hπ C hx₀ hv hπv) g f a b ↔
      f x₀ = a + b * g x₀ ∧
        fderiv ℂ (f ∘ C.ψ) (C.φ x₀) v = b * fderiv ℂ (g ∘ C.ψ) (C.φ x₀) v := by
  rw [ModEqLinear, support_mkDoublePt]; simp only [mem_singleton_iff, forall_eq]
  dsimp only [mkDoublePt]; rw [dif_pos rfl]
  have hlin : IsHolGermAt d E x₀ (fun y => f y - a - b * g y) :=
    isHolGermAt_sub (isHolGermAt_sub hf (isHolGermAt_const x₀ a))
      (isHolGermAt_mul (isHolGermAt_const x₀ b) hg)
  rw [C.germIn_doubleIdeal_iff hx₀ v hlin]
  obtain ⟨Ug, hUg, hxg, hfg'⟩ := C.pushGerm_hol hx₀ hg
  obtain ⟨Uf, hUf, hxf, hff'⟩ := C.pushGerm_hol hx₀ hf
  have hdg : DifferentiableAt ℂ (g ∘ C.ψ) (C.φ x₀) :=
    (mdifferentiableOn_iff_differentiableOn.mp hfg' _ hxg).differentiableAt (hUg.mem_nhds hxg)
  have hdf : DifferentiableAt ℂ (f ∘ C.ψ) (C.φ x₀) :=
    (mdifferentiableOn_iff_differentiableOn.mp hff' _ hxf).differentiableAt (hUf.mem_nhds hxf)
  have hfd : fderiv ℂ ((fun y => f y - a - b * g y) ∘ C.ψ) (C.φ x₀) v =
      fderiv ℂ (f ∘ C.ψ) (C.φ x₀) v - b * fderiv ℂ (g ∘ C.ψ) (C.φ x₀) v := by
    have hh := ((hdf.hasFDerivAt.sub_const a).sub (hdg.hasFDerivAt.const_mul b)).fderiv
    exact (congrArg (fun L : CSpace d →L[ℂ] ℂ => L v) hh).trans (by simp)
  rw [hfd]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linear_combination h1, by linear_combination h2⟩,
    fun ⟨h1, h2⟩ => ⟨by linear_combination h1, by linear_combination h2⟩⟩

lemma hilb2_trichotomy {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π) (Z : Hilb2Rel d E π) :
    (∃ (x₁ x₂ : E) (hne : x₁ ≠ x₂) (hπeq : π x₁ = π x₂), Z = mkTwoPt hπ x₁ x₂ hne hπeq) ∨
    (∃ x₀ : E, Support Z = {x₀} ∧ Module.finrank ℂ (HolGerm d E x₀ ⧸ Z.ideal x₀) = 2 ∧
      ∀ (C : ChartData d E) (hx₀ : x₀ ∈ C.U),
        ∃ (v : CSpace d) (hv : v ≠ 0) (hπv : fderiv ℂ (π ∘ C.ψ) (C.φ x₀) v = 0),
          Z = mkDoublePt hπ C hx₀ hv hπv) := by
  classical
  let S : Finset E := Z.finite_support.toFinset
  have hpos : ∀ x ∈ S, 0 < Module.finrank ℂ (HolGerm d E x ⧸ Z.ideal x) := fun x hx => by
    have hne : Z.ideal x ≠ ⊤ := Z.finite_support.mem_toFinset.mp hx
    have := Z.module_finite x
    have : Nontrivial (HolGerm d E x ⧸ Z.ideal x) := Ideal.Quotient.nontrivial_iff.mpr hne
    exact Module.finrank_pos
  have hsum : (∑ x ∈ S, Module.finrank ℂ (HolGerm d E x ⧸ Z.ideal x)) = 2 := by
    rw [← Z.length_eq_two, finsum_eq_sum_of_support_subset _ (s := S)]
    intro x hx; rw [Function.mem_support] at hx
    refine Z.finite_support.mem_toFinset.mpr fun ht => hx ?_
    rw [ht]
    have : Subsingleton (HolGerm d E x ⧸ (⊤ : Ideal (HolGerm d E x))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  have hcard_le : S.card ≤ 2 := by
    have hc : S.card = ∑ _x ∈ S, 1 := by simp
    rw [hc, ← hsum]; exact Finset.sum_le_sum fun x hx => hpos x hx
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr (by
    by_contra hem; simp [Finset.not_nonempty_iff_eq_empty.mp hem] at hsum)
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with hc1 | hc2
  · right
    obtain ⟨x₀, hSx₀⟩ := Finset.card_eq_one.mp hc1
    have hsupp : Support Z = {x₀} := by
      ext x; change x ∈ {y | Z.ideal y ≠ ⊤} ↔ x = x₀
      rw [← Z.finite_support.mem_toFinset, show Z.finite_support.toFinset = S from rfl, hSx₀]
      simp
    have hfr2 : Module.finrank ℂ (HolGerm d E x₀ ⧸ Z.ideal x₀) = 2 := by simpa [hSx₀] using hsum
    refine ⟨x₀, hsupp, hfr2, fun C hx₀ => ?_⟩
    have := Z.module_finite x₀
    obtain ⟨v, hv, hIv⟩ := C.eq_doubleIdeal_of_finrank_two hx₀ hfr2
    have hfib := Z.in_fiber.choose_spec x₀
    rw [hIv] at hfib
    have hgh : IsHolGermAt d E x₀ (fun y => π y - hilbProj Z) :=
      ⟨univ, isOpen_univ, mem_univ x₀, hπ.mdifferentiableOn.sub mdifferentiableOn_const⟩
    obtain ⟨_, hder⟩ := (C.germIn_doubleIdeal_iff hx₀ v hgh).mp hfib
    have hd : DifferentiableAt ℂ (π ∘ C.ψ) (C.φ x₀) :=
      ((C.comp_ψ_diff (W := univ) hπ.mdifferentiableOn) (C.φ x₀)
        ⟨C.maps_φ hx₀, show C.ψ (C.φ x₀) ∈ univ from mem_univ _⟩).differentiableAt
        (Filter.mem_of_superset (C.open_V.mem_nhds (C.maps_φ hx₀))
          fun z hz => ⟨hz, show C.ψ z ∈ univ from mem_univ _⟩)
    have hder' : fderiv ℂ (π ∘ C.ψ) (C.φ x₀) v = 0 :=
      (congrArg (fun L : CSpace d →L[ℂ] ℂ => L v)
        (hd.hasFDerivAt.sub_const (hilbProj Z)).fderiv).symm.trans hder
    refine ⟨v, hv, hder', hilb2_ext (funext fun x => ?_)⟩
    dsimp only [mkDoublePt]
    by_cases hx : x = x₀
    · subst hx; rw [dif_pos rfl, hIv]
    · have htop : Z.ideal x = ⊤ :=
        by_contra fun hne => hx (by have hm : x ∈ Support Z := hne; rwa [hsupp, mem_singleton_iff] at hm)
      rw [dif_neg hx, htop]
  · left
    obtain ⟨x₁, x₂, hne, hSpair⟩ := Finset.card_eq_two.mp hc2
    have hsum' : Module.finrank ℂ (HolGerm d E x₁ ⧸ Z.ideal x₁) +
        Module.finrank ℂ (HolGerm d E x₂ ⧸ Z.ideal x₂) = 2 := by
      rwa [hSpair, Finset.sum_pair hne] at hsum
    have hp1 := hpos x₁ (by simp [hSpair]); have hp2 := hpos x₂ (by simp [hSpair])
    have := Z.module_finite x₁; have := Z.module_finite x₂
    have hI1 : Z.ideal x₁ = maxIdeal d E x₁ := eq_maxIdeal_of_finrank_one (by omega)
    have hI2 : Z.ideal x₂ = maxIdeal d E x₂ := eq_maxIdeal_of_finrank_one (by omega)
    have hm1 : x₁ ∈ Support Z := Z.finite_support.mem_toFinset.mp (by
      change x₁ ∈ S; rw [hSpair]; simp)
    have hm2 : x₂ ∈ Support Z := Z.finite_support.mem_toFinset.mp (by
      change x₂ ∈ S; rw [hSpair]; simp)
    have hπeq : π x₁ = π x₂ :=
      (hilbProj_eq_of_mem_support Z hm1).symm.trans (hilbProj_eq_of_mem_support Z hm2)
    refine ⟨x₁, x₂, hne, hπeq, hilb2_ext (funext fun x => ?_)⟩
    dsimp only [mkTwoPt]
    by_cases h : x = x₁ ∨ x = x₂
    · rw [if_pos h]; rcases h with rfl | rfl <;> assumption
    · have hnotS : x ∉ S := by rw [hSpair]; simp [h]
      have htop : Z.ideal x = ⊤ :=
        by_contra fun hne' => hnotS (Z.finite_support.mem_toFinset.mpr hne')
      rw [if_neg h, htop]

/-! ### 3.3 `IsHolomorphicFamily` calculus and `GoodChart` atlas framework -/

lemma family_change_gen {d m : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} {S : Set (CSpace m)} (hS : IsOpen S)
    {γ : CSpace m → Hilb2Rel d E π} (hγ : IsHolomorphicFamily S γ)
    {s₀ : CSpace m} (hs₀ : s₀ ∈ S) {U_h : Set E} (hUh : IsOpen U_h)
    {h : E → ℂ} (hh : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) h U_h)
    (hsupp₀ : Support (γ s₀) ⊆ U_h) (hgen₀ : ∀ a : ℂ, ¬ ModEqLinear (γ s₀) h h a 0) :
    ∃ S' : Set (CSpace m), IsOpen S' ∧ s₀ ∈ S' ∧ S' ⊆ S ∧
      (∀ s ∈ S', Support (γ s) ⊆ U_h ∧ ∀ a : ℂ, ¬ ModEqLinear (γ s) h h a 0) ∧
      ∀ (U : Set E) (f : E → ℂ), IsOpen U → MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) f U →
        Support (γ s₀) ⊆ U →
        ∃ (S₁ : Set (CSpace m)) (α β : CSpace m → ℂ),
          IsOpen S₁ ∧ s₀ ∈ S₁ ∧ S₁ ⊆ S' ∧
          DifferentiableOn ℂ α S₁ ∧ DifferentiableOn ℂ β S₁ ∧
          ∀ s ∈ S₁, ModEqLinear (γ s) h f (α s) (β s) := by
  obtain ⟨husc, S₀, U₀, g, hS₀, hs₀₀, hU₀, hg, hg_gen, hexp⟩ := hγ s₀ hs₀
  obtain ⟨Su, hSu, hs₀u, hSu_sub⟩ := husc U_h hUh hsupp₀
  obtain ⟨Sh, ah, bh, hSh, hs₀h, hSh₀, hah, hbh, hmod_h⟩ :=
    hexp U_h h hUh hh s₀ ⟨hs₀, hs₀₀⟩ hsupp₀
  have hbh₀ : bh s₀ ≠ 0 := fun h0 => hgen₀ (ah s₀) fun x hx => by
    have hm := hmod_h s₀ ⟨hs₀, hs₀h⟩ x hx; rw [h0] at hm
    exact germInIdeal_congr hm
      ⟨U_h, hUh, hsupp₀ hx, (hh.sub mdifferentiableOn_const).sub
        (mdifferentiableOn_const.mul hh)⟩
      (Eventually.of_forall fun _ => by ring)
  let S' : Set (CSpace m) := ((S ∩ Sh) ∩ {s | bh s ≠ 0}) ∩ Su
  have hS'_open : IsOpen S' :=
    (hbh.continuousOn.isOpen_inter_preimage (hS.inter hSh) isOpen_ne).inter hSu
  have hs₀' : s₀ ∈ S' := ⟨⟨⟨hs₀, hs₀h⟩, hbh₀⟩, hs₀u⟩
  refine ⟨S', hS'_open, hs₀', fun _ hs => hs.1.1.1, ?_, ?_⟩
  · intro s hs
    have hsupps : Support (γ s) ⊆ U_h := hSu_sub s ⟨hs.1.1.1, hs.2⟩
    have hsuppg : Support (γ s) ⊆ U₀ := (hg_gen s ⟨hs.1.1.1, hSh₀ hs.1.1.2⟩).1
    refine ⟨hsupps, fun a ha => (hg_gen s ⟨hs.1.1.1, hSh₀ hs.1.1.2⟩).2 ((a - ah s) / bh s)
      fun x hx => ?_⟩
    have hbne : bh s ≠ 0 := hs.1.2
    have hcomb := germInIdeal_add (germInIdeal_const_mul (bh s)⁻¹ (ha x hx))
      (germInIdeal_const_mul (-(bh s)⁻¹) (hmod_h s hs.1.1 x hx))
    exact germInIdeal_congr hcomb
      ⟨U₀, hU₀, hsuppg hx, (hg.sub mdifferentiableOn_const).sub
        (mdifferentiableOn_const.mul hg)⟩
      (Eventually.of_forall fun _ => by field_simp [hbne]; ring)
  · intro U f hU hf hsuppf
    obtain ⟨Sf, af, bf, hSf, hs₀f, _, haf, hbf, hmod_f⟩ :=
      hexp U f hU hf s₀ ⟨hs₀, hs₀₀⟩ hsuppf
    obtain ⟨Suf, hSuf, hs₀uf, hSuf_sub⟩ := husc U hU hsuppf
    let S₁ : Set (CSpace m) := (S' ∩ Sf) ∩ Suf
    have hS₁ : IsOpen S₁ := (hS'_open.inter hSf).inter hSuf
    have hsubf : S₁ ⊆ S ∩ Sf := fun _ hs => ⟨hs.1.1.1.1.1, hs.1.2⟩
    have hsubh : S₁ ⊆ S ∩ Sh := fun _ hs => hs.1.1.1.1
    have hbinv : DifferentiableOn ℂ (fun s => (bh s)⁻¹) S₁ := fun s hs =>
      (differentiableAt_inv hs.1.1.1.2).comp_differentiableWithinAt s ((hbh.mono hsubh) s hs)
    let β : CSpace m → ℂ := fun s => bf s * (bh s)⁻¹
    let α : CSpace m → ℂ := fun s => af s - β s * ah s
    have hβ : DifferentiableOn ℂ β S₁ := (hbf.mono hsubf).mul hbinv
    have hα : DifferentiableOn ℂ α S₁ := (haf.mono hsubf).sub (hβ.mul (hah.mono hsubh))
    refine ⟨S₁, α, β, hS₁, ⟨⟨hs₀', hs₀f⟩, hs₀uf⟩, fun _ hs => hs.1.1, hα, hβ, fun s hs x hx => ?_⟩
    have hbne : bh s ≠ 0 := hs.1.1.1.2
    have hcomb := germInIdeal_add (hmod_f s (hsubf hs) x hx)
      (germInIdeal_const_mul (-β s) (hmod_h s (hsubh hs) x hx))
    have hxU : x ∈ U := hSuf_sub s ⟨hs.1.1.1.1.1, hs.2⟩ hx
    have hxUh : x ∈ U_h := hSu_sub s ⟨hs.1.1.1.1.1, hs.1.1.2⟩ hx
    exact germInIdeal_congr hcomb
      ⟨U ∩ U_h, hU.inter hUh, ⟨hxU, hxUh⟩,
        ((hf.mono inter_subset_left).sub mdifferentiableOn_const).sub
          (mdifferentiableOn_const.mul (hh.mono inter_subset_right))⟩
      (Eventually.of_forall fun _ => by simp only [α, β]; field_simp [hbne]; ring)

lemma isHolomorphicFamily_pullback {d m n : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {π : E → ℂ}
    {S : Set (CSpace m)} (hS : IsOpen S) {T : Set (CSpace n)}
    {γ : CSpace n → Hilb2Rel d E π} (hγ : IsHolomorphicFamily T γ)
    {φ : CSpace m → CSpace n} (hφ : DifferentiableOn ℂ φ S) (hmaps : MapsTo φ S T) :
    IsHolomorphicFamily S (γ ∘ φ) := by
  intro s₀ hs₀
  obtain ⟨husc, T₀, U₀, g, hT₀, ht₀, hU₀, hg, hgen, hexp⟩ := hγ (φ s₀) (hmaps hs₀)
  refine ⟨fun U hU hsub => ?_, ?_⟩
  · obtain ⟨T₁, hT₁, ht₁, hsub₁⟩ := husc U hU hsub
    exact ⟨S ∩ φ ⁻¹' T₁, hφ.continuousOn.isOpen_inter_preimage hS hT₁, ⟨hs₀, ht₁⟩,
      fun s hs => hsub₁ (φ s) ⟨hmaps hs.1, hs.2.2⟩⟩
  · let S₀ : Set (CSpace m) := S ∩ φ ⁻¹' T₀
    have hS₀ : IsOpen S₀ := hφ.continuousOn.isOpen_inter_preimage hS hT₀
    refine ⟨S₀, U₀, g, hS₀, ⟨hs₀, ht₀⟩, hU₀, hg,
      fun s hs => hgen (φ s) ⟨hmaps hs.1, hs.2.2⟩, fun U f hU hf s₁ hs₁ hsub => ?_⟩
    obtain ⟨T₁, a, b, hT₁, ht₁, _, ha, hb, hmod⟩ :=
      hexp U f hU hf (φ s₁) ⟨hmaps hs₁.1, hs₁.2.2⟩ hsub
    let S₁ : Set (CSpace m) := S₀ ∩ φ ⁻¹' T₁
    have hS₁ : IsOpen S₁ :=
      (hφ.continuousOn.mono inter_subset_left).isOpen_inter_preimage hS₀ hT₁
    have hm₁ : MapsTo φ (S ∩ S₁) (T ∩ T₁) := fun s hs => ⟨hmaps hs.1, hs.2.2⟩
    exact ⟨S₁, a ∘ φ, b ∘ φ, hS₁, ⟨hs₁.2, ht₁⟩, inter_subset_left,
      ha.comp (hφ.mono inter_subset_left) hm₁, hb.comp (hφ.mono inter_subset_left) hm₁,
      fun s hs => hmod (φ s) (hm₁ hs)⟩

lemma isHolomorphicFamily_of_local {d m : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {π : E → ℂ}
    {S : Set (CSpace m)} {γ : CSpace m → Hilb2Rel d E π}
    (hloc : ∀ s₀ ∈ S, ∃ S' : Set (CSpace m), IsOpen S' ∧ s₀ ∈ S' ∧ S' ⊆ S ∧
      IsHolomorphicFamily S' γ) :
    IsHolomorphicFamily S γ := by
  intro s₀ hs₀
  obtain ⟨S', hS', hs₀', _, hγ'⟩ := hloc s₀ hs₀
  obtain ⟨husc, S₀, U₀, g, hS₀, hs₀₀, hU₀, hg, hgen, hexp⟩ := hγ' s₀ hs₀'
  refine ⟨fun U hU hsub => ?_, ?_⟩
  · obtain ⟨S₁, hS₁, hs₁, h1⟩ := husc U hU hsub
    exact ⟨S' ∩ S₁, hS'.inter hS₁, ⟨hs₀', hs₁⟩, fun s hs => h1 s hs.2⟩
  · refine ⟨S' ∩ S₀, U₀, g, hS'.inter hS₀, ⟨hs₀', hs₀₀⟩, hU₀, hg,
      fun s hs => hgen s hs.2, fun U f hU hf s₁ hs₁ hsub => ?_⟩
    obtain ⟨S₁, a, b, hS₁, hs₁₁, hS₁₀, ha, hb, hmod⟩ := hexp U f hU hf s₁ hs₁.2 hsub
    exact ⟨S' ∩ S₁, a, b, hS'.inter hS₁, ⟨hs₁.2.1, hs₁₁⟩,
      fun _ hs => ⟨hs.1, hS₁₀ hs.2⟩,
      ha.mono fun _ hs => hs.2, hb.mono fun _ hs => hs.2, fun s hs => hmod s hs.2⟩

lemma isHolomorphicFamily_congr {d m : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {π : E → ℂ}
    {S : Set (CSpace m)} {γ₁ γ₂ : CSpace m → Hilb2Rel d E π}
    (h1 : IsHolomorphicFamily S γ₁) (heq : ∀ s ∈ S, γ₁ s = γ₂ s) :
    IsHolomorphicFamily S γ₂ := by
  intro s₀ hs₀
  obtain ⟨husc, S₀, U₀, g, hS₀, hs₀₀, hU₀, hg, hgen, hexp⟩ := h1 s₀ hs₀
  refine ⟨fun U hU hsub => ?_, S₀, U₀, g, hS₀, hs₀₀, hU₀, hg,
    fun s hs => heq s hs.1 ▸ hgen s hs, fun U f hU hf s₁ hs₁ hsub => ?_⟩
  · obtain ⟨S₁, o₁, m₁, h⟩ := husc U hU (by rwa [heq s₀ hs₀])
    exact ⟨S₁, o₁, m₁, fun s hs => heq s hs.1 ▸ h s hs⟩
  · obtain ⟨S₁, a, b, o₁, m₁, sub₁, ha, hb, hm⟩ :=
      hexp U f hU hf s₁ hs₁ (by rwa [heq s₁ hs₁.1])
    exact ⟨S₁, a, b, o₁, m₁, sub₁, ha, hb, fun s hs => heq s hs.1 ▸ hm s hs⟩

lemma mdifferentiableOn_piecewise_disjoint {d : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {U₁ U₂ : Set E} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hdisj : Disjoint U₁ U₂) {f : E → ℂ} (hf : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) f U₁) :
    MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) (U₁.indicator f) (U₁ ∪ U₂) := by
  intro x hx
  rcases hx with hx₁ | hx₂
  · have ha : MDifferentiableAt (cModel d) 𝓘(ℂ, ℂ) f x :=
      (hf x hx₁).mdifferentiableAt (hU₁.mem_nhds hx₁)
    have hev : U₁.indicator f =ᶠ[𝓝 x] f := by
      filter_upwards [hU₁.mem_nhds hx₁] with y hy using Set.indicator_of_mem hy f
    exact (ha.congr_of_eventuallyEq hev).mdifferentiableWithinAt
  · have ha : MDifferentiableAt (cModel d) 𝓘(ℂ, ℂ) (fun _ : E => (0 : ℂ)) x :=
      mdifferentiableAt_const
    have hev : U₁.indicator f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hU₂.mem_nhds hx₂] with y hy using
        Set.indicator_of_notMem (fun hy₁ => hdisj.le_bot ⟨hy₁, hy⟩) f
    exact (ha.congr_of_eventuallyEq hev).mdifferentiableWithinAt

structure GoodChart (d : ℕ) (E : Type) [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    (π : E → ℂ) where
  pe : PartialEquiv (Hilb2Rel d E π) (CSpace (2 * d - 1))
  open_target : IsOpen pe.target
  inv_family : IsHolomorphicFamily pe.target pe.symm
  to_hol : ∀ {m : ℕ} {S : Set (CSpace m)}, IsOpen S →
    ∀ {γ : CSpace m → Hilb2Rel d E π}, IsHolomorphicFamily S γ →
    ∀ s₀ ∈ S, γ s₀ ∈ pe.source →
      ∃ S' : Set (CSpace m), IsOpen S' ∧ s₀ ∈ S' ∧ S' ⊆ S ∧
        MapsTo γ S' pe.source ∧ DifferentiableOn ℂ (pe ∘ γ) S'
  open_hit : ∀ {W : Set E}, IsOpen W →
    IsOpen {p ∈ pe.target | (Support (pe.symm p) ∩ W).Nonempty}
  proj_hol : DifferentiableOn ℂ (hilbProj ∘ pe.symm) pe.target
  crit_ok : ∀ p ∈ pe.target, fderiv ℂ (hilbProj ∘ pe.symm) p = 0 →
    hilbProj (pe.symm p) = 0 ∧
      ∃ (Ω₁ Ω₂ : Set (CSpace (2 * d - 1))) (α β : CSpace (2 * d - 1) → CSpace (2 * d - 1)),
        IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ p ∈ Ω₁ ∧ Ω₁ ⊆ pe.target ∧ α p = 0 ∧
        BijOn α Ω₁ Ω₂ ∧ MapsTo β Ω₂ Ω₁ ∧
        (∀ q ∈ Ω₁, β (α q) = q) ∧ (∀ w ∈ Ω₂, α (β w) = w) ∧
        DifferentiableOn ℂ α Ω₁ ∧ DifferentiableOn ℂ β Ω₂ ∧
        ∀ q ∈ Ω₁, hilbProj (pe.symm q) =
          ∑ i : Fin (2 * d - 1), if i.1 < d then (α q i) ^ 2 else 0

/-! ### 3.4 Chart Family A: Disjoint two-point charts (Types I and II) -/

noncomputable def twoPtGoodChart {d : ℕ} (hd : 3 ≤ d) {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (Z_def : Hilb2Rel d E π)
    (C₁ C₂ : ChartData d E) (r₂ : ℝ) (t₀ : ℂ)
    (hdisj : Disjoint C₁.U C₂.U)
    (hV₂ : C₂.V = ball 0 r₂)
    (hsubm₂ : ∀ x ∈ C₂.U, π x = t₀ + C₂.φ x ⟨0, by omega⟩)
    (hπ_bnd : ∀ x ∈ C₁.U, ‖π x - t₀‖ < r₂)
    (hmode : (∀ x ∈ C₁.U, π x = t₀ + C₁.φ x ⟨0, by omega⟩) ∨
             (t₀ = 0 ∧ ∀ x ∈ C₁.U, π x = ∑ i : Fin d, (C₁.φ x i) ^ 2)) :
    GoodChart d E π := by
  classical
  let src : Set (Hilb2Rel d E π) :=
    {Z | ∃ (x₁ x₂ : E) (hne : x₁ ≠ x₂) (hπeq : π x₁ = π x₂),
      x₁ ∈ C₁.U ∧ x₂ ∈ C₂.U ∧ Z = mkTwoPt hπ x₁ x₂ hne hπeq}
  let fstP : CSpace (2 * d - 1) → CSpace d := fun p i => p ⟨i.1, by omega⟩
  let tgt : Set (CSpace (2 * d - 1)) :=
    {p | fstP p ∈ C₁.V} ∩
      ⋂ j : Fin (d - 1), {p : CSpace (2 * d - 1) | ‖p ⟨d + j.1, by omega⟩‖ < r₂}
  have htgt_open : IsOpen tgt :=
    (C₁.open_V.preimage (continuous_pi fun _ => continuous_apply _)).inter
      (isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply _).norm continuous_const)
  have hfstP_diff : Differentiable ℂ fstP :=
    differentiable_pi.mpr fun _ => differentiable_apply _
  let x₁Of : CSpace (2 * d - 1) → E := fun p => C₁.ψ (fstP p)
  let mkZ₂ : CSpace (2 * d - 1) → CSpace d := fun p i =>
    if i.1 = 0 then π (x₁Of p) - t₀ else p ⟨d + (i.1 - 1), by omega⟩
  have hmkZ₂_mem : ∀ p ∈ tgt, mkZ₂ p ∈ C₂.V := fun p hp => by
    have hr₂_pos : 0 < r₂ := lt_of_le_of_lt (norm_nonneg _) (hπ_bnd _ (C₁.maps_ψ hp.1))
    rw [hV₂, mem_ball_zero_iff, pi_norm_lt_iff hr₂_pos]
    intro i
    by_cases hi : i.1 = 0
    · simp only [mkZ₂, hi, ↓reduceIte]; exact hπ_bnd _ (C₁.maps_ψ hp.1)
    · simp only [mkZ₂, hi, ↓reduceIte]
      exact (mem_iInter.mp hp.2) ⟨i.1 - 1, by omega⟩
  have hmkZ₂_diff : DifferentiableOn ℂ mkZ₂ tgt := differentiableOn_pi.mpr fun i => by
    by_cases hi : i.1 = 0
    · simp only [mkZ₂, hi, ↓reduceIte]
      have hπψ : DifferentiableOn ℂ (fun p => π (x₁Of p)) tgt := by
        rw [← mdifferentiableOn_iff_differentiableOn]
        exact hπ.comp_mdifferentiableOn
          (C₁.hol_ψ.comp hfstP_diff.mdifferentiable.mdifferentiableOn fun _ hp => hp.1)
      exact hπψ.sub_const t₀
    · simp only [mkZ₂, hi, ↓reduceIte]; exact (differentiable_apply _).differentiableOn
  let x₂Of : CSpace (2 * d - 1) → E := fun p => C₂.ψ (mkZ₂ p)
  have hx₁_hol : MDifferentiableOn (cModel (2 * d - 1)) (cModel d) x₁Of tgt :=
    C₁.hol_ψ.comp hfstP_diff.mdifferentiable.mdifferentiableOn fun _ hp => hp.1
  have hx₂_hol : MDifferentiableOn (cModel (2 * d - 1)) (cModel d) x₂Of tgt :=
    C₂.hol_ψ.comp (mdifferentiableOn_iff_differentiableOn.mpr hmkZ₂_diff) hmkZ₂_mem
  have hne_pair : ∀ {x₁ x₂ : E}, x₁ ∈ C₁.U → x₂ ∈ C₂.U → x₁ ≠ x₂ :=
    fun hx₁ hx₂ heq => hdisj.le_bot ⟨hx₁, heq ▸ hx₂⟩
  have hπ_pair : ∀ p ∈ tgt, π (x₁Of p) = π (x₂Of p) := fun p hp => by
    have hm := hmkZ₂_mem p hp
    rw [hsubm₂ _ (C₂.maps_ψ hm), C₂.right_inv _ hm]; simp [mkZ₂]
  have hpair_uniq : ∀ {x₁ x₂ y₁ y₂ : E} {h1 : x₁ ≠ x₂} {p1 : π x₁ = π x₂}
      {h2 : y₁ ≠ y₂} {p2 : π y₁ = π y₂},
      x₁ ∈ C₁.U → x₂ ∈ C₂.U → y₁ ∈ C₁.U → y₂ ∈ C₂.U →
      mkTwoPt hπ x₁ x₂ h1 p1 = mkTwoPt hπ y₁ y₂ h2 p2 → x₁ = y₁ ∧ x₂ = y₂ := by
    intro x₁ x₂ y₁ y₂ h1 p1 h2 p2 hx₁ hx₂ hy₁ hy₂ heq
    have hs : ({x₁, x₂} : Set E) = {y₁, y₂} := by
      rw [← support_mkTwoPt hπ h1 p1, heq, support_mkTwoPt hπ h2 p2]
    have h1m : x₁ = y₁ ∨ x₁ = y₂ := by
      have hm : x₁ ∈ ({y₁, y₂} : Set E) := hs ▸ mem_insert x₁ {x₂}
      simpa using hm
    have h2m : x₂ = y₁ ∨ x₂ = y₂ := by
      have hm : x₂ ∈ ({y₁, y₂} : Set E) := hs ▸ mem_insert_of_mem x₁ (mem_singleton x₂)
      simpa using hm
    exact ⟨h1m.resolve_right fun h => hdisj.le_bot ⟨hx₁, h ▸ hy₂⟩,
      h2m.resolve_left fun h => hdisj.le_bot ⟨h ▸ hy₁, hx₂⟩⟩
  let toF : Hilb2Rel d E π → CSpace (2 * d - 1) := fun Z =>
    if hZ : Z ∈ src then
      fun k => if hk : k.1 < d then C₁.φ hZ.choose ⟨k.1, hk⟩
               else C₂.φ hZ.choose_spec.choose ⟨k.1 - d + 1, by omega⟩
    else 0
  have htoF_eq : ∀ {x₁ x₂ : E} (hne : x₁ ≠ x₂) (hπeq : π x₁ = π x₂),
      x₁ ∈ C₁.U → x₂ ∈ C₂.U →
      toF (mkTwoPt hπ x₁ x₂ hne hπeq) = fun k : Fin (2 * d - 1) =>
        if hk : k.1 < d then C₁.φ x₁ ⟨k.1, hk⟩ else C₂.φ x₂ ⟨k.1 - d + 1, by omega⟩ := by
    intro x₁ x₂ hne hπeq hx₁ hx₂
    have hZ : mkTwoPt hπ x₁ x₂ hne hπeq ∈ src := ⟨x₁, x₂, hne, hπeq, hx₁, hx₂, rfl⟩
    simp only [toF, hZ, ↓reduceDIte]
    obtain ⟨_, _, h1', h2', heq⟩ := hZ.choose_spec.choose_spec
    obtain ⟨e1, e2⟩ := hpair_uniq h1' h2' hx₁ hx₂ heq.symm
    ext k; by_cases hk : k.1 < d
    · simp only [hk, ↓reduceDIte, e1]
    · simp only [hk, ↓reduceDIte, e2]
  let invF : CSpace (2 * d - 1) → Hilb2Rel d E π := fun p =>
    if hp : p ∈ tgt then
      mkTwoPt hπ (x₁Of p) (x₂Of p)
        (hne_pair (C₁.maps_ψ hp.1) (C₂.maps_ψ (hmkZ₂_mem p hp))) (hπ_pair p hp)
    else Z_def
  let pe : PartialEquiv (Hilb2Rel d E π) (CSpace (2 * d - 1)) :=
    { toFun := toF
      invFun := invF
      source := src
      target := tgt
      map_source' := fun Z hZ => by
        obtain ⟨x₁, x₂, hne, hπeq, hx₁, hx₂, rfl⟩ := hZ
        rw [htoF_eq hne hπeq hx₁ hx₂]
        refine ⟨?_, mem_iInter.mpr fun j => ?_⟩
        · have heq : (fstP fun k : Fin (2 * d - 1) =>
              if hk : k.1 < d then C₁.φ x₁ ⟨k.1, hk⟩
              else C₂.φ x₂ ⟨k.1 - d + 1, by omega⟩) = C₁.φ x₁ := by
            ext i; simp [fstP, i.2]
          have h1 : C₁.φ x₁ ∈ C₁.V := C₁.maps_φ hx₁; rw [← heq] at h1; exact h1
        · have hj2 := j.2
          have hlt : ¬ (d + j.1 < d) := by omega
          change ‖(if hk : d + j.1 < d then C₁.φ x₁ ⟨d + j.1, hk⟩
            else C₂.φ x₂ ⟨d + j.1 - d + 1, by omega⟩)‖ < r₂
          rw [dif_neg hlt]
          have hz2 : C₂.φ x₂ ∈ ball 0 r₂ := hV₂ ▸ C₂.maps_φ hx₂
          exact lt_of_le_of_lt (norm_le_pi_norm (C₂.φ x₂) _) (mem_ball_zero_iff.mp hz2)
      map_target' := fun p hp => by
        dsimp only [invF]; rw [dif_pos hp]
        exact ⟨_, _, _, _, C₁.maps_ψ hp.1, C₂.maps_ψ (hmkZ₂_mem p hp), rfl⟩
      left_inv' := fun Z hZ => by
        obtain ⟨x₁, x₂, hne, hπeq, hx₁, hx₂, rfl⟩ := hZ
        have htp : toF (mkTwoPt hπ x₁ x₂ hne hπeq) ∈ tgt := by
          rw [htoF_eq hne hπeq hx₁ hx₂]
          refine ⟨by
              have heq : (fstP fun k : Fin (2 * d - 1) =>
                  if hk : k.1 < d then C₁.φ x₁ ⟨k.1, hk⟩
                  else C₂.φ x₂ ⟨k.1 - d + 1, by omega⟩) = C₁.φ x₁ := by
                ext i; simp [fstP, i.2]
              have h1 : C₁.φ x₁ ∈ C₁.V := C₁.maps_φ hx₁; rw [← heq] at h1; exact h1,
            mem_iInter.mpr fun j => ?_⟩
          have hlt : ¬ (d + j.1 < d) := by omega
          change ‖(if hk : d + j.1 < d then _ else _)‖ < r₂
          rw [dif_neg hlt]
          exact lt_of_le_of_lt (norm_le_pi_norm (C₂.φ x₂) _)
            (mem_ball_zero_iff.mp (hV₂ ▸ C₂.maps_φ hx₂))
        simp only [invF, htp, ↓reduceDIte]
        have he1 : x₁Of (toF (mkTwoPt hπ x₁ x₂ hne hπeq)) = x₁ := by
          have : fstP (toF (mkTwoPt hπ x₁ x₂ hne hπeq)) = C₁.φ x₁ := by
            rw [htoF_eq hne hπeq hx₁ hx₂]; ext i; simp [fstP, i.2]
          simp [x₁Of, this, C₁.left_inv x₁ hx₁]
        have he2 : x₂Of (toF (mkTwoPt hπ x₁ x₂ hne hπeq)) = x₂ := by
          have : mkZ₂ (toF (mkTwoPt hπ x₁ x₂ hne hπeq)) = C₂.φ x₂ := by
            ext i; by_cases hi : i.1 = 0
            · simp only [mkZ₂, hi, ↓reduceIte, he1, hπeq, hsubm₂ x₂ hx₂]
              rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; ring
            · simp only [mkZ₂, hi, ↓reduceIte, htoF_eq hne hπeq hx₁ hx₂]
              have hlt : ¬ (d + (i.1 - 1) < d) := by omega
              simp only [hlt, ↓reduceDIte]
              have hi2 := i.2; congr 1; exact Fin.ext (by dsimp only; omega)
          simp [x₂Of, this, C₂.left_inv x₂ hx₂]
        exact mkTwoPt_eq_of_set hπ _ _ hne hπeq fun x => by rw [he1, he2]
      right_inv' := fun p hp => by
        dsimp only [invF]; rw [dif_pos hp]
        rw [htoF_eq _ _ (C₁.maps_ψ hp.1) (C₂.maps_ψ (hmkZ₂_mem p hp))]
        ext k; by_cases hk : k.1 < d
        · simp [hk, C₁.right_inv _ hp.1, fstP]
        · simp only [hk, ↓reduceDIte, C₂.right_inv _ (hmkZ₂_mem p hp), mkZ₂]
          have hne0 : k.1 - d + 1 ≠ 0 := by omega
          have hk2 := k.2; simp only [hne0, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega) }
  have hproj_eq : ∀ p ∈ tgt, hilbProj (pe.symm p) = π (x₁Of p) := fun p hp => by
    change hilbProj (invF p) = π (x₁Of p)
    dsimp only [invF]; rw [dif_pos hp]
    exact hilbProj_eq_of_mem_support _ (by rw [support_mkTwoPt]; simp)
  have hsupp_eq : ∀ p ∈ tgt, Support (pe.symm p) = {x₁Of p, x₂Of p} := fun p hp => by
    change Support (invF p) = _; dsimp only [invF]; rw [dif_pos hp]; rw [support_mkTwoPt]
  let gInd : E → ℂ := C₁.U.indicator (fun _ => 1)
  have hgInd_hol : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) gInd (C₁.U ∪ C₂.U) :=
    mdifferentiableOn_piecewise_disjoint C₁.open_U C₂.open_U hdisj mdifferentiableOn_const
  refine
    { pe := pe
      open_target := htgt_open
      inv_family := fun p₀ hp₀ => by
        refine ⟨fun U hU hsub => ?_, tgt, C₁.U ∪ C₂.U, gInd, htgt_open, hp₀,
          C₁.open_U.union C₂.open_U, hgInd_hol, fun p hp => ?_, fun U f hU hf p₁ hp₁ hsub => ?_⟩
        · rw [hsupp_eq p₀ hp₀, pair_subset_iff] at hsub
          let S₁ := (tgt ∩ x₁Of ⁻¹' U) ∩ (tgt ∩ x₂Of ⁻¹' U)
          refine ⟨S₁, (hx₁_hol.continuousOn.isOpen_inter_preimage htgt_open hU).inter
            (hx₂_hol.continuousOn.isOpen_inter_preimage htgt_open hU),
            ⟨⟨hp₀, hsub.1⟩, ⟨hp₀, hsub.2⟩⟩, fun p hp => ?_⟩
          rw [hsupp_eq p hp.1, pair_subset_iff]; exact ⟨hp.2.1.2, hp.2.2.2⟩
        · have hp' := hp.1
          have h1U : x₁Of p ∈ C₁.U := C₁.maps_ψ hp'.1
          have h2U : x₂Of p ∈ C₂.U := C₂.maps_ψ (hmkZ₂_mem p hp')
          refine ⟨by rw [hsupp_eq p hp', pair_subset_iff]; exact ⟨Or.inl h1U, Or.inr h2U⟩,
            fun a ha => ?_⟩
          change ModEqLinear (invF p) gInd gInd a 0 at ha
          dsimp only [invF] at ha; rw [dif_pos hp'] at ha
          have hg1 : IsHolGermAt d E (x₁Of p) gInd :=
            ⟨C₁.U ∪ C₂.U, C₁.open_U.union C₂.open_U, Or.inl h1U, hgInd_hol⟩
          have hg2 : IsHolGermAt d E (x₂Of p) gInd :=
            ⟨C₁.U ∪ C₂.U, C₁.open_U.union C₂.open_U, Or.inr h2U, hgInd_hol⟩
          obtain ⟨e1, e2⟩ := (modEqLinear_mkTwoPt hπ _ _ hg1 hg2 hg1 hg2).mp ha
          have v1 : gInd (x₁Of p) = 1 := Set.indicator_of_mem h1U _
          have v2 : gInd (x₂Of p) = 0 :=
            Set.indicator_of_notMem (fun h => hdisj.le_bot ⟨h, h2U⟩) _
          simp only [v1, v2, zero_mul, add_zero] at e1 e2
          exact one_ne_zero (e1.trans e2.symm)
        · have hp₁' := hp₁.1
          rw [hsupp_eq p₁ hp₁', pair_subset_iff] at hsub
          let S₁ := (tgt ∩ x₁Of ⁻¹' U) ∩ (tgt ∩ x₂Of ⁻¹' U)
          have hS₁ : IsOpen S₁ :=
            (hx₁_hol.continuousOn.isOpen_inter_preimage htgt_open hU).inter
              (hx₂_hol.continuousOn.isOpen_inter_preimage htgt_open hU)
          have hf1 : DifferentiableOn ℂ (fun p => f (x₁Of p)) S₁ := by
            rw [← mdifferentiableOn_iff_differentiableOn]
            exact hf.comp (hx₁_hol.mono fun _ hp => hp.1.1) fun _ hp => hp.1.2
          have hf2 : DifferentiableOn ℂ (fun p => f (x₂Of p)) S₁ := by
            rw [← mdifferentiableOn_iff_differentiableOn]
            exact hf.comp (hx₂_hol.mono fun _ hp => hp.2.1) fun _ hp => hp.2.2
          have hsub1 : tgt ∩ S₁ ⊆ S₁ := inter_subset_right
          refine ⟨S₁, fun p => f (x₂Of p), fun p => f (x₁Of p) - f (x₂Of p),
            hS₁, ⟨⟨hp₁', hsub.1⟩, ⟨hp₁', hsub.2⟩⟩, fun _ hp => hp.1.1,
            hf2.mono hsub1, (hf1.sub hf2).mono hsub1, fun p hp => ?_⟩
          have hpt := hp.1
          have h1U := C₁.maps_ψ hpt.1; have h2U := C₂.maps_ψ (hmkZ₂_mem p hpt)
          change ModEqLinear (invF p) gInd f _ _
          dsimp only [invF]; rw [dif_pos hpt]
          rw [modEqLinear_mkTwoPt hπ _ _
            ⟨C₁.U ∪ C₂.U, C₁.open_U.union C₂.open_U, Or.inl h1U, hgInd_hol⟩
            ⟨C₁.U ∪ C₂.U, C₁.open_U.union C₂.open_U, Or.inr h2U, hgInd_hol⟩
            ⟨U, hU, hp.2.1.2, hf⟩ ⟨U, hU, hp.2.2.2, hf⟩]
          have v1 : gInd (x₁Of p) = 1 := Set.indicator_of_mem h1U _
          have v2 : gInd (x₂Of p) = 0 :=
            Set.indicator_of_notMem (fun h => hdisj.le_bot ⟨h, h2U⟩) _
          rw [v1, v2]; constructor <;> ring
      to_hol := fun {m S} hS {γ} hγ s₀ hs₀ hγ₀ => by
        obtain ⟨x10, x20, hne0, hpieq0, hx10, hx20, heq0⟩ := hγ₀
        have hsupp₀ : Support (γ s₀) ⊆ C₁.U ∪ C₂.U := by
          rw [heq0, support_mkTwoPt, pair_subset_iff]; exact ⟨Or.inl hx10, Or.inr hx20⟩
        have hgen₀ : ∀ a : ℂ, ¬ ModEqLinear (γ s₀) gInd gInd a 0 := fun a ha => by
          rw [heq0] at ha
          have hg1 : IsHolGermAt d E x10 gInd :=
            ⟨C₁.U ∪ C₂.U, C₁.open_U.union C₂.open_U, Or.inl hx10, hgInd_hol⟩
          have hg2 : IsHolGermAt d E x20 gInd :=
            ⟨C₁.U ∪ C₂.U, C₁.open_U.union C₂.open_U, Or.inr hx20, hgInd_hol⟩
          obtain ⟨e1, e2⟩ := (modEqLinear_mkTwoPt hπ _ _ hg1 hg2 hg1 hg2).mp ha
          have v1 : gInd x10 = 1 := Set.indicator_of_mem hx10 _
          have v2 : gInd x20 = 0 := Set.indicator_of_notMem (fun h => hdisj.le_bot ⟨h, hx20⟩) _
          simp only [v1, v2, zero_mul, add_zero] at e1 e2
          exact one_ne_zero (e1.trans e2.symm)
        obtain ⟨S', hS', hs₀', hS'S, hS'_gen, hS'_exp⟩ :=
          family_change_gen hS hγ hs₀ (C₁.open_U.union C₂.open_U) hgInd_hol hsupp₀ hgen₀
        have hmem_src : ∀ s ∈ S', γ s ∈ src := fun s hs => by
          obtain ⟨hsub, hng⟩ := hS'_gen s hs
          have hnot1 : ¬ Support (γ s) ⊆ C₁.U := fun h1 => hng 1 fun x hx =>
            germInIdeal_congr
              ⟨⟨univ, isOpen_univ, mem_univ x, mdifferentiableOn_const⟩, ((γ s).ideal x).zero_mem⟩
              ⟨C₁.U, C₁.open_U, h1 hx, ((hgInd_hol.mono subset_union_left).sub
                mdifferentiableOn_const).sub
                (mdifferentiableOn_const.mul (hgInd_hol.mono subset_union_left))⟩
              (by filter_upwards [C₁.open_U.mem_nhds (h1 hx)] with y hy
                  simp [gInd, Set.indicator_of_mem hy])
          have hnot2 : ¬ Support (γ s) ⊆ C₂.U := fun h2 => hng 0 fun x hx =>
            germInIdeal_congr
              ⟨⟨univ, isOpen_univ, mem_univ x, mdifferentiableOn_const⟩, ((γ s).ideal x).zero_mem⟩
              ⟨C₂.U, C₂.open_U, h2 hx, ((hgInd_hol.mono subset_union_right).sub
                mdifferentiableOn_const).sub
                (mdifferentiableOn_const.mul (hgInd_hol.mono subset_union_right))⟩
              (by filter_upwards [C₂.open_U.mem_nhds (h2 hx)] with y hy
                  simp [gInd, Set.indicator_of_notMem (fun h => hdisj.le_bot ⟨h, hy⟩)])
          rcases hilb2_trichotomy hπ (γ s) with ⟨y₁, y₂, hne, hpe, hZ⟩ | ⟨y₀, hsy, _, _⟩
          · have hpair : {y₁, y₂} ⊆ C₁.U ∪ C₂.U := by
              rwa [hZ, support_mkTwoPt] at hsub
            rcases hpair (mem_insert y₁ _) with h11 | h12 <;>
              rcases hpair (mem_insert_of_mem y₁ (mem_singleton y₂)) with h21 | h22
            · exact absurd (by rw [hZ, support_mkTwoPt, pair_subset_iff]; exact ⟨h11, h21⟩) hnot1
            · exact ⟨y₁, y₂, hne, hpe, h11, h22, hZ⟩
            · exact ⟨y₂, y₁, hne.symm, hpe.symm, h21, h12, hZ.trans (mkTwoPt_comm hπ hne hpe)⟩
            · exact absurd (by rw [hZ, support_mkTwoPt, pair_subset_iff]; exact ⟨h12, h22⟩) hnot2
          · rw [hsy, singleton_subset_iff] at hsub hnot1 hnot2
            exact hsub.elim (fun h => (hnot1 h).elim) (fun h => (hnot2 h).elim)
        -- Each coordinate `k : Fin (2*d-1)` of `toF ∘ γ` is holomorphic near `s₀`!
        have hcoord : ∀ k : Fin (2 * d - 1),
            ∃ Sk : Set (CSpace m), IsOpen Sk ∧ s₀ ∈ Sk ∧ Sk ⊆ S' ∧
              DifferentiableOn ℂ (fun s => toF (γ s) k) Sk := fun k => by
          by_cases hk : k.1 < d
          · let fk : E → ℂ := C₁.U.indicator (fun y => C₁.φ y ⟨k.1, hk⟩)
            have hfk : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) fk (C₁.U ∪ C₂.U) :=
              mdifferentiableOn_piecewise_disjoint C₁.open_U C₂.open_U hdisj (C₁.hol_coord _)
            obtain ⟨Sk, α, β, hSk, hs₀k, hSk', hα, hβ, hmod⟩ :=
              hS'_exp (C₁.U ∪ C₂.U) fk (C₁.open_U.union C₂.open_U) hfk hsupp₀
            refine ⟨Sk, hSk, hs₀k, hSk', (hα.add hβ).congr fun s hs => ?_⟩
            obtain ⟨y₁, y₂, hne, hpe, hy₁, hy₂, hZ⟩ := hmem_src s (hSk' hs)
            have hm := hmod s hs; rw [hZ] at hm ⊢
            rw [htoF_eq hne hpe hy₁ hy₂]; simp only [hk, ↓reduceDIte]
            have ⟨e1, _⟩ := (modEqLinear_mkTwoPt hπ hne hpe
              ⟨_, C₁.open_U.union C₂.open_U, Or.inl hy₁, hgInd_hol⟩
              ⟨_, C₁.open_U.union C₂.open_U, Or.inr hy₂, hgInd_hol⟩
              ⟨_, C₁.open_U.union C₂.open_U, Or.inl hy₁, hfk⟩
              ⟨_, C₁.open_U.union C₂.open_U, Or.inr hy₂, hfk⟩).mp hm
            simpa [fk, gInd, Set.indicator_of_mem hy₁] using e1
          · let j : Fin d := ⟨k.1 - d + 1, by omega⟩
            let fk : E → ℂ := C₂.U.indicator (fun y => C₂.φ y j)
            have hfk : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) fk (C₁.U ∪ C₂.U) := by
              rw [union_comm]
              exact mdifferentiableOn_piecewise_disjoint C₂.open_U C₁.open_U hdisj.symm
                (C₂.hol_coord j)
            obtain ⟨Sk, α, _, hSk, hs₀k, hSk', hα, _, hmod⟩ :=
              hS'_exp (C₁.U ∪ C₂.U) fk (C₁.open_U.union C₂.open_U) hfk hsupp₀
            refine ⟨Sk, hSk, hs₀k, hSk', hα.congr fun s hs => ?_⟩
            obtain ⟨y₁, y₂, hne, hpe, hy₁, hy₂, hZ⟩ := hmem_src s (hSk' hs)
            have hm := hmod s hs; rw [hZ] at hm ⊢
            rw [htoF_eq hne hpe hy₁ hy₂]; simp only [hk, ↓reduceDIte]
            have ⟨_, e2⟩ := (modEqLinear_mkTwoPt hπ hne hpe
              ⟨_, C₁.open_U.union C₂.open_U, Or.inl hy₁, hgInd_hol⟩
              ⟨_, C₁.open_U.union C₂.open_U, Or.inr hy₂, hgInd_hol⟩
              ⟨_, C₁.open_U.union C₂.open_U, Or.inl hy₁, hfk⟩
              ⟨_, C₁.open_U.union C₂.open_U, Or.inr hy₂, hfk⟩).mp hm
            have vg : gInd y₂ = 0 :=
              Set.indicator_of_notMem (fun h => hdisj.le_bot ⟨h, hy₂⟩) _
            simpa [fk, j, vg, Set.indicator_of_mem hy₂] using e2
        choose Sk hSk_open hs₀k hSk_sub hSk_diff using hcoord
        let S_all : Set (CSpace m) := S' ∩ ⋂ k : Fin (2 * d - 1), Sk k
        refine ⟨S_all, hS'.inter (isOpen_iInter_of_finite hSk_open),
          ⟨hs₀', mem_iInter.mpr hs₀k⟩, fun _ hs => hS'S hs.1,
          fun s hs => hmem_src s hs.1,
          differentiableOn_pi.mpr fun k =>
            (hSk_diff k).mono fun _ hs => (mem_iInter.mp hs.2) k⟩
      open_hit := fun {W} hW => by
        have heq : {p ∈ tgt | (Support (pe.symm p) ∩ W).Nonempty} =
            (tgt ∩ x₁Of ⁻¹' W) ∪ (tgt ∩ x₂Of ⁻¹' W) := by
          ext p; constructor
          · rintro ⟨hp, x, hxs, hxW⟩
            rw [hsupp_eq p hp] at hxs
            rcases hxs with rfl | rfl
            · exact Or.inl ⟨hp, hxW⟩
            · exact Or.inr ⟨hp, hxW⟩
          · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
            · exact ⟨hp, x₁Of p, by rw [hsupp_eq p hp]; simp, h1⟩
            · exact ⟨hp, x₂Of p, by rw [hsupp_eq p hp]; simp, h2⟩
        rw [heq]
        exact (hx₁_hol.continuousOn.isOpen_inter_preimage htgt_open hW).union
          (hx₂_hol.continuousOn.isOpen_inter_preimage htgt_open hW)
      proj_hol := by
        have hd1 : DifferentiableOn ℂ (fun p => π (x₁Of p)) tgt := by
          rw [← mdifferentiableOn_iff_differentiableOn]
          exact hπ.comp_mdifferentiableOn hx₁_hol
        exact hd1.congr fun p hp => hproj_eq p hp
      crit_ok := fun p hp hcrit => by
        rcases hmode with hsub1 | ⟨rfl, hlef1⟩
        · exfalso
          have hform : ∀ q ∈ tgt, (hilbProj ∘ pe.symm) q = t₀ + q ⟨0, by omega⟩ := fun q hq => by
            change hilbProj (pe.symm q) = _
            rw [hproj_eq q hq, hsub1 _ (C₁.maps_ψ hq.1), C₁.right_inv _ hq.1]
          have hev : (hilbProj ∘ pe.symm) =ᶠ[𝓝 p] fun q => t₀ + q ⟨0, by omega⟩ :=
            eventually_of_mem (htgt_open.mem_nhds hp) hform
          have hfd : HasFDerivAt (hilbProj ∘ pe.symm)
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2 * d - 1) => ℂ)
                ⟨0, by omega⟩) p :=
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2 * d - 1) => ℂ)
              ⟨0, by omega⟩).hasFDerivAt.const_add t₀)).congr_of_eventuallyEq hev
          have h1 := congrArg (fun L => L (Pi.single ⟨0, by omega⟩ (1 : ℂ)))
            (hfd.fderiv.symm.trans hcrit)
          simp at h1
        · have hform : ∀ q ∈ tgt, (hilbProj ∘ pe.symm) q =
              ∑ i : Fin (2 * d - 1), if i.1 < d then (q i) ^ 2 else 0 := fun q hq => by
            change hilbProj (pe.symm q) = _
            rw [hproj_eq q hq, hlef1 _ (C₁.maps_ψ hq.1), C₁.right_inv _ hq.1]
            symm
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin d))
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          have hev : (hilbProj ∘ pe.symm) =ᶠ[𝓝 p]
              fun q => ∑ i : Fin (2 * d - 1), if i.1 < d then (q i) ^ 2 else 0 :=
            eventually_of_mem (htgt_open.mem_nhds hp) hform
          have hfd_sum : HasFDerivAt
              (fun q : CSpace (2 * d - 1) =>
                ∑ i : Fin (2 * d - 1), if i.1 < d then (q i) ^ 2 else 0)
              (∑ i : Fin (2 * d - 1), if i.1 < d then
                (2 * p i) • ContinuousLinearMap.proj (R := ℂ)
                  (φ := fun _ : Fin (2 * d - 1) => ℂ) i else 0) p := by
            exact HasFDerivAt.fun_sum fun i _ => by
              by_cases hi : i.1 < d
              · simp only [hi, ↓reduceIte]
                exact (((ContinuousLinearMap.proj (R := ℂ)
                  (φ := fun _ : Fin (2 * d - 1) => ℂ) i).hasFDerivAt (x := p)).pow 2).congr_fderiv
                  (by ext v; simp)
              · simp only [hi, ↓reduceIte]; exact hasFDerivAt_const 0 p
          have hpi0 : ∀ i : Fin (2 * d - 1), i.1 < d → p i = 0 := fun i hi => by
            have h0 := congrArg (fun L => L (Pi.single i (1 : ℂ)))
              ((hfd_sum.congr_of_eventuallyEq hev).fderiv.symm.trans hcrit)
            simp only [sum_apply, zero_apply] at h0
            rw [Finset.sum_eq_single i] at h0
            · simp only [hi, ↓reduceIte, smul_apply, ContinuousLinearMap.proj_apply,
                Pi.single_eq_same, smul_eq_mul, mul_one] at h0
              exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
            · intro j _ hji
              by_cases hj : j.1 < d
              · simp [hj, Pi.single_eq_of_ne hji]
              · simp [hj]
            · intro h; exact absurd (Finset.mem_univ i) h
          have hval0 : hilbProj (pe.symm p) = 0 := by
            change (hilbProj ∘ pe.symm) p = 0; rw [hform p hp]
            exact Finset.sum_eq_zero fun i _ => by
              by_cases hi : i.1 < d
              · simp [hi, hpi0 i hi]
              · simp [hi]
          let shift : CSpace (2 * d - 1) := fun i => if i.1 < d then 0 else p i
          let α : CSpace (2 * d - 1) → CSpace (2 * d - 1) := fun q => q - shift
          let β : CSpace (2 * d - 1) → CSpace (2 * d - 1) := fun w => w + shift
          have hαp : α p = 0 := by
            ext i; by_cases hi : i.1 < d
            · simp [α, shift, hi, hpi0 i hi]
            · simp [α, shift, hi]
          exact ⟨hval0, tgt, β ⁻¹' tgt, α, β, htgt_open,
            htgt_open.preimage (continuous_id.add continuous_const),
            hp, Subset.rfl, hαp,
            ⟨fun q hq => by change q - shift + shift ∈ tgt; simpa using hq,
              fun a _ b _ h => sub_left_inj.mp h,
              fun w hw => ⟨β w, hw, by simp [α, β]⟩⟩,
            fun _ hw => hw, fun _ _ => by simp [α, β], fun _ _ => by simp [α, β],
            (differentiable_id.sub_const shift).differentiableOn,
            (differentiable_id.add_const shift).differentiableOn,
            fun q hq => by
              change (hilbProj ∘ pe.symm) q = _; rw [hform q hq]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i.1 < d <;> simp [α, shift, hi]⟩ }

/-! ### 3.5 Chart Family B: Unified local Hilbert charts (Types III and IV) -/

/-- Unified fiber subspace in a single chart `C` from parameters `(c, u, σ)` with `u k = 1`:
for `σ = 0` it is the double point at `C.ψ c` along `u`; for `σ = w² ≠ 0` it is the unordered
two-point pair `{C.ψ (c + w • u), C.ψ (c - w • u)}`. -/
noncomputable def mkLocalHilb {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) (k : Fin d) (c u : CSpace d) (σ : ℂ)
    (huk : u k = 1) (hin : ∀ w : ℂ, w ^ 2 = σ → c + w • u ∈ C.V)
    (hfib2 : ∀ w : ℂ, w ^ 2 = σ → w ≠ 0 → π (C.ψ (c + w • u)) = π (C.ψ (c - w • u)))
    (hfib0 : σ = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0) : Hilb2Rel d E π := by
  classical
  exact if hσ : σ = 0 then
    have hcV : c ∈ C.V := by simpa using hin 0 (by simp [hσ])
    have hu0 : u ≠ 0 := fun h => one_ne_zero (huk.symm.trans (congrFun h k))
    have hπu : fderiv ℂ (π ∘ C.ψ) (C.φ (C.ψ c)) u = 0 := by
      rw [C.right_inv c hcV]; exact hfib0 hσ
    mkDoublePt hπ C (C.maps_ψ hcV) hu0 hπu
  else
    let w : ℂ := σ ^ ((1 : ℂ) / 2)
    have hw : w ^ 2 = σ := by
      simp only [w, ← Complex.cpow_nat_mul]
      rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
    have hw0 : w ≠ 0 := fun h0 => hσ (by rw [← hw, h0, zero_pow two_ne_zero])
    have hpV : c + w • u ∈ C.V := hin w hw
    have hmV : c - w • u ∈ C.V := by
      simpa [sub_eq_add_neg, neg_smul] using hin (-w) (by rw [neg_sq, hw])
    have hne : C.ψ (c + w • u) ≠ C.ψ (c - w • u) := fun he => by
      have := congrFun ((C.right_inv _ hpV).symm.trans
        ((congrArg C.φ he).trans (C.right_inv _ hmV))) k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, huk, mul_one] at this
      exact hw0 (mul_eq_zero.mp (show 2 * w = 0 by linear_combination this)
        |>.resolve_left two_ne_zero)
    mkTwoPt hπ (C.ψ (c + w • u)) (C.ψ (c - w • u)) hne (hfib2 w hw hw0)

lemma mkLocalHilb_of_sq_ne {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) (k : Fin d) (c u : CSpace d) (σ : ℂ)
    (huk : u k = 1) (hin : ∀ w : ℂ, w ^ 2 = σ → c + w • u ∈ C.V)
    (hfib2 : ∀ w : ℂ, w ^ 2 = σ → w ≠ 0 → π (C.ψ (c + w • u)) = π (C.ψ (c - w • u)))
    (hfib0 : σ = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0)
    {w : ℂ} (hw : w ^ 2 = σ) (hw0 : w ≠ 0) (hne : C.ψ (c + w • u) ≠ C.ψ (c - w • u)) :
    mkLocalHilb hπ C k c u σ huk hin hfib2 hfib0 =
      mkTwoPt hπ (C.ψ (c + w • u)) (C.ψ (c - w • u)) hne (hfib2 w hw hw0) := by
  have hσ : σ ≠ 0 := fun h0 => hw0 (eq_zero_of_pow_eq_zero (hw.trans h0))
  simp only [mkLocalHilb, hσ, ↓reduceDIte]
  set w₁ : ℂ := σ ^ ((1 : ℂ) / 2)
  have hw₁ : w₁ ^ 2 = σ := by
    simp only [w₁, ← Complex.cpow_nat_mul]
    rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw₁.trans hw.symm) with he | he
  · exact mkTwoPt_eq_of_set hπ _ _ _ _ fun x => by
      change x = C.ψ (c + w₁ • u) ∨ x = C.ψ (c - w₁ • u) ↔ _; rw [he]
  · have e1 : c + w₁ • u = c - w • u := by rw [he, neg_smul, ← sub_eq_add_neg]
    have e2 : c - w₁ • u = c + w • u := by rw [he, neg_smul, sub_neg_eq_add]
    exact mkTwoPt_eq_of_set hπ _ _ _ _ fun x => by
      change x = C.ψ (c + w₁ • u) ∨ x = C.ψ (c - w₁ • u) ↔ _; rw [e1, e2, or_comm]

lemma support_mkLocalHilb {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) (k : Fin d) (c u : CSpace d) (σ : ℂ)
    (huk : u k = 1) (hin : ∀ w : ℂ, w ^ 2 = σ → c + w • u ∈ C.V)
    (hfib2 : ∀ w : ℂ, w ^ 2 = σ → w ≠ 0 → π (C.ψ (c + w • u)) = π (C.ψ (c - w • u)))
    (hfib0 : σ = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0) :
    Support (mkLocalHilb hπ C k c u σ huk hin hfib2 hfib0) =
      {x | ∃ w : ℂ, w ^ 2 = σ ∧ x = C.ψ (c + w • u)} := by
  by_cases hσ : σ = 0
  · simp only [mkLocalHilb, hσ, ↓reduceDIte, support_mkDoublePt]
    ext x; simp
  · set w : ℂ := σ ^ ((1 : ℂ) / 2)
    have hw : w ^ 2 = σ := by
      simp only [w, ← Complex.cpow_nat_mul]
      rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
    simp only [mkLocalHilb, hσ, ↓reduceDIte, support_mkTwoPt]
    ext x; constructor
    · rintro (rfl | rfl)
      · exact ⟨w, hw, rfl⟩
      · exact ⟨-w, by rw [neg_sq, hw], by rw [neg_smul, ← sub_eq_add_neg]⟩
    · rintro ⟨w', hw', rfl⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw'.trans hw.symm) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by change C.ψ (c + (-w) • u) = C.ψ (c - w • u); rw [neg_smul, ← sub_eq_add_neg])

lemma modEqLinear_mkLocalHilb_of_cauchy {d : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) (k : Fin d) (c u : CSpace d) (σ : ℂ)
    (huk : u k = 1) (hin : ∀ w : ℂ, w ^ 2 = σ → c + w • u ∈ C.V)
    (hfib2 : ∀ w : ℂ, w ^ 2 = σ → w ≠ 0 → π (C.ψ (c + w • u)) = π (C.ψ (c - w • u)))
    (hfib0 : σ = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0)
    {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) f U)
    {A B : ℂ}
    (hval : ∀ w : ℂ, w ^ 2 = σ → C.ψ (c + w • u) ∈ U ∧ f (C.ψ (c + w • u)) = A + B * w)
    (hzero : σ = 0 → A = f (C.ψ c) ∧ B = fderiv ℂ (f ∘ C.ψ) c u) :
    ModEqLinear (mkLocalHilb hπ C k c u σ huk hin hfib2 hfib0)
      (fun y => C.φ y k) f (A - B * c k) B := by
  let g : E → ℂ := fun y => C.φ y k
  have hg : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) g C.U := C.hol_coord k
  by_cases hσ : σ = 0
  · obtain ⟨hA, hB⟩ := hzero hσ
    have hcV : c ∈ C.V := by simpa using hin 0 (by simp [hσ])
    have hcU : C.ψ c ∈ U := by simpa using (hval 0 (by simp [hσ])).1
    simp only [mkLocalHilb, hσ, ↓reduceDIte]
    rw [modEqLinear_mkDoublePt hπ C (C.maps_ψ hcV) _ _
      ⟨C.U, C.open_U, C.maps_ψ hcV, hg⟩ ⟨U, hU, hcU, hf⟩]
    rw [C.right_inv c hcV, C.fderiv_coord_ψ hcV k]
    simp only [g, C.right_inv c hcV, ContinuousLinearMap.proj_apply, huk, mul_one, hA, hB]
    exact ⟨by ring, trivial⟩
  · set w : ℂ := σ ^ ((1 : ℂ) / 2)
    have hw : w ^ 2 = σ := by
      simp only [w, ← Complex.cpow_nat_mul]
      rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
    have hmw : (-w) ^ 2 = σ := by rw [neg_sq, hw]
    have hpV := hin w hw
    have hmV : c - w • u ∈ C.V := by simpa [sub_eq_add_neg, neg_smul] using hin (-w) hmw
    obtain ⟨hpU, hpF⟩ := hval w hw
    obtain ⟨hmU, hmF⟩ := hval (-w) hmw
    simp only [neg_smul, ← sub_eq_add_neg] at hmU hmF
    simp only [mkLocalHilb, hσ, ↓reduceDIte]
    rw [modEqLinear_mkTwoPt hπ _ _
      ⟨C.U, C.open_U, C.maps_ψ hpV, hg⟩ ⟨C.U, C.open_U, C.maps_ψ hmV, hg⟩
      ⟨U, hU, hpU, hf⟩ ⟨U, hU, hmU, hf⟩]
    simp only [g, C.right_inv _ hpV, C.right_inv _ hmV, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, huk, mul_one, hpF, hmF]
    constructor <;> ring

lemma not_modEqLinear_coord_mkLocalHilb {d : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) (k : Fin d) (c u : CSpace d) (σ : ℂ)
    (huk : u k = 1) (hin : ∀ w : ℂ, w ^ 2 = σ → c + w • u ∈ C.V)
    (hfib2 : ∀ w : ℂ, w ^ 2 = σ → w ≠ 0 → π (C.ψ (c + w • u)) = π (C.ψ (c - w • u)))
    (hfib0 : σ = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0) (a : ℂ) :
    ¬ ModEqLinear (mkLocalHilb hπ C k c u σ huk hin hfib2 hfib0)
        (fun y => C.φ y k) (fun y => C.φ y k) a 0 := by
  let g : E → ℂ := fun y => C.φ y k
  have hg : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) g C.U := C.hol_coord k
  intro ha
  by_cases hσ : σ = 0
  · have hcV : c ∈ C.V := by simpa using hin 0 (by simp [hσ])
    simp only [mkLocalHilb, hσ, ↓reduceDIte] at ha
    obtain ⟨_, hd⟩ := (modEqLinear_mkDoublePt hπ C (C.maps_ψ hcV) _ _
      ⟨C.U, C.open_U, C.maps_ψ hcV, hg⟩ ⟨C.U, C.open_U, C.maps_ψ hcV, hg⟩).mp ha
    rw [C.right_inv c hcV, C.fderiv_coord_ψ hcV k] at hd
    simp [huk] at hd
  · set w : ℂ := σ ^ ((1 : ℂ) / 2)
    have hw : w ^ 2 = σ := by
      simp only [w, ← Complex.cpow_nat_mul]
      rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
    have hw0 : w ≠ 0 := fun h0 => hσ (by rw [← hw, h0, zero_pow two_ne_zero])
    have hpV := hin w hw
    have hmV : c - w • u ∈ C.V := by
      simpa [sub_eq_add_neg, neg_smul] using hin (-w) (by rw [neg_sq, hw])
    simp only [mkLocalHilb, hσ, ↓reduceDIte] at ha
    obtain ⟨e1, e2⟩ := (modEqLinear_mkTwoPt hπ _ _
      ⟨C.U, C.open_U, C.maps_ψ hpV, hg⟩ ⟨C.U, C.open_U, C.maps_ψ hmV, hg⟩
      ⟨C.U, C.open_U, C.maps_ψ hpV, hg⟩ ⟨C.U, C.open_U, C.maps_ψ hmV, hg⟩).mp ha
    simp only [g, C.right_inv _ hpV, C.right_inv _ hmV, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, huk, mul_one, zero_mul, add_zero] at e1 e2
    exact hw0 ((mul_eq_zero.mp (show 2 * w = 0 by linear_combination e1 - e2)).resolve_left
      two_ne_zero)

/-- Uniqueness and extraction of `(c, u, σ)` from any `Z : Hilb2Rel d E π` supported in `C.U`
with `φ · k` nonconstant mod `Z`. -/
lemma extract_localHilb_params {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) (k : Fin d) {Z : Hilb2Rel d E π}
    (hsupp : Support Z ⊆ C.U)
    (hgen : ∀ a : ℂ, ¬ ModEqLinear Z (fun y => C.φ y k) (fun y => C.φ y k) a 0) :
    ∃ (c u : CSpace d) (σ : ℂ) (huk : u k = 1)
      (hin : ∀ w : ℂ, w ^ 2 = σ → c + w • u ∈ C.V)
      (hfib2 : ∀ w : ℂ, w ^ 2 = σ → w ≠ 0 → π (C.ψ (c + w • u)) = π (C.ψ (c - w • u)))
      (hfib0 : σ = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0),
      Z = mkLocalHilb hπ C k c u σ huk hin hfib2 hfib0 := by
  let g : E → ℂ := fun y => C.φ y k
  have hg : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) g C.U := C.hol_coord k
  rcases hilb2_trichotomy hπ Z with ⟨x₁, x₂, hne, hπeq, rfl⟩ | ⟨x₀, hsx, _, hall⟩
  · rw [support_mkTwoPt, pair_subset_iff] at hsupp
    obtain ⟨hx₁, hx₂⟩ := hsupp
    set z₁ := C.φ x₁; set z₂ := C.φ x₂
    have hzk : z₁ k ≠ z₂ k := fun he => hgen (z₁ k) <|
      (modEqLinear_mkTwoPt hπ hne hπeq ⟨C.U, C.open_U, hx₁, hg⟩ ⟨C.U, C.open_U, hx₂, hg⟩
        ⟨C.U, C.open_U, hx₁, hg⟩ ⟨C.U, C.open_U, hx₂, hg⟩).mpr
        ⟨by simp [g, z₁], by simp [g, z₁, z₂, he]⟩
    let c : CSpace d := (2 : ℂ)⁻¹ • (z₁ + z₂)
    let w₀ : ℂ := (z₁ k - z₂ k) / 2
    have hw₀ : w₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hzk) two_ne_zero
    let u : CSpace d := (2 * w₀)⁻¹ • (z₁ - z₂)
    let σ : ℂ := w₀ ^ 2
    have huk : u k = 1 := by
      simp only [u, w₀, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hne' : z₁ k - z₂ k ≠ 0 := sub_ne_zero.mpr hzk
      field_simp [hne']
    have hplus : c + w₀ • u = z₁ := by
      ext i; simp only [c, u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hw₀]; ring
    have hminus : c - w₀ • u = z₂ := by
      ext i; simp only [c, u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hw₀]; ring
    have hin : ∀ w : ℂ, w ^ 2 = σ → c + w • u ∈ C.V := fun w hw => by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with rfl | rfl
      · rw [hplus]; exact C.maps_φ hx₁
      · rw [neg_smul, ← sub_eq_add_neg, hminus]; exact C.maps_φ hx₂
    have hfib2 : ∀ w : ℂ, w ^ 2 = σ → w ≠ 0 →
        π (C.ψ (c + w • u)) = π (C.ψ (c - w • u)) := fun w hw _ => by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with rfl | rfl
      · rw [hplus, hminus, C.left_inv x₁ hx₁, C.left_inv x₂ hx₂]; exact hπeq
      · rw [neg_smul, ← sub_eq_add_neg, sub_neg_eq_add, hplus, hminus,
          C.left_inv x₁ hx₁, C.left_inv x₂ hx₂]; exact hπeq.symm
    have hfib0 : σ = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0 := fun h0 =>
      absurd (eq_zero_of_pow_eq_zero h0) hw₀
    refine ⟨c, u, σ, huk, hin, hfib2, hfib0, ?_⟩
    have hne' : C.ψ (c + w₀ • u) ≠ C.ψ (c - w₀ • u) := by
      rw [hplus, hminus, C.left_inv x₁ hx₁, C.left_inv x₂ hx₂]; exact hne
    rw [mkLocalHilb_of_sq_ne hπ C k c u σ huk hin hfib2 hfib0 rfl hw₀ hne']
    exact mkTwoPt_eq_of_set hπ _ _ _ _ fun x => by
      rw [hplus, hminus, C.left_inv x₁ hx₁, C.left_inv x₂ hx₂]
  · have hx₀ : x₀ ∈ C.U := hsupp (by simp [hsx])
    obtain ⟨v, hv, hπv, rfl⟩ := hall C hx₀
    have hvk : v k ≠ 0 := fun h0 => hgen (C.φ x₀ k) <|
      (modEqLinear_mkDoublePt hπ C hx₀ hv hπv
        ⟨C.U, C.open_U, hx₀, hg⟩ ⟨C.U, C.open_U, hx₀, hg⟩).mpr
        ⟨by simp [g], by rw [C.fderiv_coord_ψ (C.maps_φ hx₀) k]; simp [h0]⟩
    let c : CSpace d := C.φ x₀
    let u : CSpace d := (v k)⁻¹ • v
    have huk : u k = 1 := by simp [u, inv_mul_cancel₀ hvk]
    have hin : ∀ w : ℂ, w ^ 2 = (0 : ℂ) → c + w • u ∈ C.V := fun w hw => by
      rw [eq_zero_of_pow_eq_zero hw, zero_smul, add_zero]; exact C.maps_φ hx₀
    have hfib2 : ∀ w : ℂ, w ^ 2 = (0 : ℂ) → w ≠ 0 →
        π (C.ψ (c + w • u)) = π (C.ψ (c - w • u)) := fun w hw hw0 =>
      absurd (eq_zero_of_pow_eq_zero hw) hw0
    have hfib0 : (0 : ℂ) = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0 := fun _ => by
      simp [u, c, map_smul, hπv]
    refine ⟨c, u, 0, huk, hin, hfib2, hfib0, ?_⟩
    simp only [mkLocalHilb, ↓reduceDIte]
    have hcx : C.ψ c = x₀ := C.left_inv x₀ hx₀
    have mkDoublePt_eq : ∀ {y : E} (hy : y ∈ C.U) (hu' : u ≠ 0)
        (hp' : fderiv ℂ (π ∘ C.ψ) (C.φ y) u = 0) (hyx : y = x₀),
        mkDoublePt hπ C hx₀ hv hπv = mkDoublePt hπ C hy hu' hp' := by
      rintro y hy hu' hp' rfl
      refine hilb2_ext (funext fun x => ?_)
      dsimp only [mkDoublePt]
      by_cases hx : x = y
      · subst hx; rw [dif_pos rfl, dif_pos rfl]
        exact (C.doubleIdeal_smul hx₀ (inv_ne_zero hvk) v).symm
      · rw [dif_neg hx, dif_neg hx]
    exact mkDoublePt_eq _ _ _ hcx

lemma mkLocalHilb_modEq_coords {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) (k : Fin d) (c u : CSpace d) (σ : ℂ)
    (huk : u k = 1) (hin : ∀ w : ℂ, w ^ 2 = σ → c + w • u ∈ C.V)
    (hfib2 : ∀ w : ℂ, w ^ 2 = σ → w ≠ 0 → π (C.ψ (c + w • u)) = π (C.ψ (c - w • u)))
    (hfib0 : σ = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0) :
    ModEqLinear (mkLocalHilb hπ C k c u σ huk hin hfib2 hfib0)
      (fun y => C.φ y k) (fun y => (C.φ y k) ^ 2) (σ - (c k) ^ 2) (2 * c k) ∧
    ∀ j : Fin d, ModEqLinear (mkLocalHilb hπ C k c u σ huk hin hfib2 hfib0)
      (fun y => C.φ y k) (fun y => C.φ y j) (c j - u j * c k) (u j) := by
  constructor
  · have hpow : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) (fun y => (C.φ y k) ^ 2) C.U :=
      (C.hol_coord k).pow 2
    have h1 := modEqLinear_mkLocalHilb_of_cauchy hπ C k c u σ huk hin hfib2 hfib0
      C.open_U hpow (A := (c k) ^ 2 + σ) (B := 2 * c k)
      (fun w hw => ⟨C.maps_ψ (hin w hw), by
        rw [C.right_inv _ (hin w hw)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, huk, mul_one, ← hw]; ring⟩)
      (fun hσ => by
        have hcV : c ∈ C.V := by simpa using hin 0 (by simp [hσ])
        refine ⟨by simp [hσ, C.right_inv c hcV], ?_⟩
        have hev : ((fun y => (C.φ y k) ^ 2) ∘ C.ψ) =ᶠ[𝓝 c] fun z : CSpace d => (z k) ^ 2 := by
          filter_upwards [C.open_V.mem_nhds hcV] with z hz
          simp [C.right_inv z hz]
        have hfd := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
          k).hasFDerivAt (x := c)).pow 2).congr_of_eventuallyEq hev
        rw [hfd.fderiv]; simp [huk, pow_one])
    rwa [show (c k) ^ 2 + σ - 2 * c k * c k = σ - (c k) ^ 2 from by ring] at h1
  · intro j
    exact modEqLinear_mkLocalHilb_of_cauchy hπ C k c u σ huk hin hfib2 hfib0
      C.open_U (C.hol_coord j) (A := c j) (B := u j)
      (fun w hw => ⟨C.maps_ψ (hin w hw), by
        simp only [C.right_inv _ (hin w hw), Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩)
      (fun hσ => by
        have hcV : c ∈ C.V := by simpa using hin 0 (by simp [hσ])
        rw [C.fderiv_coord_ψ hcV j]; simp [C.right_inv c hcV])

lemma modEqLinear_unique {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} {Z : Hilb2Rel d E π} {g f : E → ℂ}
    (hgen : ∀ a : ℂ, ¬ ModEqLinear Z g g a 0)
    {a₁ b₁ a₂ b₂ : ℂ} (h1 : ModEqLinear Z g f a₁ b₁) (h2 : ModEqLinear Z g f a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hdiff : ∀ x ∈ Support Z,
      GermInIdeal d (Z.ideal x) (fun y => (a₂ - a₁) + (b₂ - b₁) * g y) := fun x hx => by
    have s := germInIdeal_add (h1 x hx) (germInIdeal_const_mul (-1) (h2 x hx))
    obtain ⟨⟨U₁, o₁, m₁, d₁⟩, _⟩ := h1 x hx
    obtain ⟨⟨U₂, o₂, m₂, d₂⟩, _⟩ := h2 x hx
    exact germInIdeal_congr s
      ⟨U₁ ∩ U₂, o₁.inter o₂, ⟨m₁, m₂⟩,
        ((d₁.mono inter_subset_left).sub (d₂.mono inter_subset_right)).congr fun y _ => by
          change (a₂ - a₁) + (b₂ - b₁) * g y = (f y - a₁ - b₁ * g y) - (f y - a₂ - b₂ * g y); ring⟩
      (Eventually.of_forall fun _ => by ring)
  by_cases hb : b₂ = b₁
  · obtain ⟨x, hx⟩ := support_nonempty Z
    have h0 := eval_zero_of_germInIdeal hx (hdiff x hx)
    simp only [hb, sub_self, zero_mul, add_zero] at h0
    exact ⟨(sub_eq_zero.mp h0).symm, hb.symm⟩
  · exfalso
    have hne : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb
    refine hgen (-(a₂ - a₁) / (b₂ - b₁)) fun x hx => ?_
    have hm := germInIdeal_const_mul (b₂ - b₁)⁻¹ (hdiff x hx)
    obtain ⟨U, oU, mU, dU⟩ := hm.1
    exact germInIdeal_congr hm
      ⟨U, oU, mU, dU.congr fun _ _ => by field_simp [hne]; ring⟩
      (Eventually.of_forall fun y => by
        change (b₂ - b₁)⁻¹ * ((a₂ - a₁) + (b₂ - b₁) * g y) = g y - -(a₂ - a₁) / (b₂ - b₁) - 0 * g y
        field_simp [hne]; ring)

lemma mkLocalHilb_inj {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (C : ChartData d E) (k : Fin d)
    {c₁ u₁ c₂ u₂ : CSpace d} {σ₁ σ₂ : ℂ}
    {hk₁ : u₁ k = 1} {hin₁ : ∀ w : ℂ, w ^ 2 = σ₁ → c₁ + w • u₁ ∈ C.V}
    {hf2₁ : ∀ w : ℂ, w ^ 2 = σ₁ → w ≠ 0 → π (C.ψ (c₁ + w • u₁)) = π (C.ψ (c₁ - w • u₁))}
    {hf0₁ : σ₁ = 0 → fderiv ℂ (π ∘ C.ψ) c₁ u₁ = 0}
    {hk₂ : u₂ k = 1} {hin₂ : ∀ w : ℂ, w ^ 2 = σ₂ → c₂ + w • u₂ ∈ C.V}
    {hf2₂ : ∀ w : ℂ, w ^ 2 = σ₂ → w ≠ 0 → π (C.ψ (c₂ + w • u₂)) = π (C.ψ (c₂ - w • u₂))}
    {hf0₂ : σ₂ = 0 → fderiv ℂ (π ∘ C.ψ) c₂ u₂ = 0}
    (heq : mkLocalHilb hπ C k c₁ u₁ σ₁ hk₁ hin₁ hf2₁ hf0₁ =
           mkLocalHilb hπ C k c₂ u₂ σ₂ hk₂ hin₂ hf2₂ hf0₂) :
    c₁ = c₂ ∧ u₁ = u₂ ∧ σ₁ = σ₂ := by
  have hng := not_modEqLinear_coord_mkLocalHilb hπ C k c₁ u₁ σ₁ hk₁ hin₁ hf2₁ hf0₁
  obtain ⟨hsq₁, hj₁⟩ := mkLocalHilb_modEq_coords hπ C k c₁ u₁ σ₁ hk₁ hin₁ hf2₁ hf0₁
  obtain ⟨hsq₂, hj₂⟩ := mkLocalHilb_modEq_coords hπ C k c₂ u₂ σ₂ hk₂ hin₂ hf2₂ hf0₂
  rw [← heq] at hsq₂ hj₂
  obtain ⟨esq, eck⟩ := modEqLinear_unique hng hsq₁ hsq₂
  have hck : c₁ k = c₂ k := mul_left_cancel₀ two_ne_zero eck
  have hσ : σ₁ = σ₂ := by rw [hck] at esq; linear_combination esq
  have hcu : ∀ j : Fin d, c₁ j = c₂ j ∧ u₁ j = u₂ j := fun j => by
    obtain ⟨ea, eb⟩ := modEqLinear_unique hng (hj₁ j) (hj₂ j)
    refine ⟨?_, eb⟩
    rw [eb, hck] at ea; linear_combination ea
  exact ⟨funext fun j => (hcu j).1, funext fun j => (hcu j).2, hσ⟩

/-- Master `GoodChart` builder for any single-chart local Hilbert parametrization
`p ↦ (cOf p, uOf p, σOf p)` with `uOf p k = 1` and polynomial recovery `recP c u σ = p`. -/
noncomputable def buildLocalHilbGoodChart {d : ℕ} {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (Z_def : Hilb2Rel d E π) (C : ChartData d E) (k : Fin d)
    (cOf uOf : CSpace (2 * d - 1) → CSpace d) (σOf : CSpace (2 * d - 1) → ℂ)
    (recP : CSpace d → CSpace d → ℂ → CSpace (2 * d - 1))
    (hc_diff : Differentiable ℂ cOf) (hu_diff : Differentiable ℂ uOf)
    (hσ_diff : Differentiable ℂ σOf)
    (huk : ∀ p, uOf p k = 1)
    (hrec_left : ∀ p, recP (cOf p) (uOf p) (σOf p) = p)
    (hrec_hol : ∀ {m : ℕ} {S : Set (CSpace m)} {c u : CSpace m → CSpace d} {σ : CSpace m → ℂ},
      DifferentiableOn ℂ c S → DifferentiableOn ℂ u S → DifferentiableOn ℂ σ S →
      DifferentiableOn ℂ (fun s => recP (c s) (u s) (σ s)) S)
    (hfib2 : ∀ p, (∀ w : ℂ, w ^ 2 = σOf p → cOf p + w • uOf p ∈ C.V) →
      ∀ w : ℂ, w ^ 2 = σOf p → w ≠ 0 →
        π (C.ψ (cOf p + w • uOf p)) = π (C.ψ (cOf p - w • uOf p)))
    (hfib0 : ∀ p, (∀ w : ℂ, w ^ 2 = σOf p → cOf p + w • uOf p ∈ C.V) →
      σOf p = 0 → fderiv ℂ (π ∘ C.ψ) (cOf p) (uOf p) = 0)
    (hrec_right : ∀ (c u : CSpace d) (σ : ℂ), u k = 1 →
      (∀ w : ℂ, w ^ 2 = σ → c + w • u ∈ C.V) →
      (∀ w : ℂ, w ^ 2 = σ → w ≠ 0 → π (C.ψ (c + w • u)) = π (C.ψ (c - w • u))) →
      (σ = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0) →
      let p := recP c u σ
      cOf p = c ∧ uOf p = u ∧ σOf p = σ)
    (projF : CSpace (2 * d - 1) → ℂ)
    (hprojF_diff : Differentiable ℂ projF)
    (hprojF_eq : ∀ p, (∀ w : ℂ, w ^ 2 = σOf p → cOf p + w • uOf p ∈ C.V) →
      ∀ w : ℂ, w ^ 2 = σOf p → π (C.ψ (cOf p + w • uOf p)) = projF p)
    (hcrit : ∀ (tgt : Set (CSpace (2 * d - 1))), IsOpen tgt →
      ∀ p ∈ tgt, fderiv ℂ projF p = 0 →
        projF p = 0 ∧
          ∃ (Ω₁ Ω₂ : Set (CSpace (2 * d - 1)))
            (α β : CSpace (2 * d - 1) → CSpace (2 * d - 1)),
            IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ p ∈ Ω₁ ∧ Ω₁ ⊆ tgt ∧ α p = 0 ∧
            BijOn α Ω₁ Ω₂ ∧ MapsTo β Ω₂ Ω₁ ∧
            (∀ q ∈ Ω₁, β (α q) = q) ∧ (∀ w ∈ Ω₂, α (β w) = w) ∧
            DifferentiableOn ℂ α Ω₁ ∧ DifferentiableOn ℂ β Ω₂ ∧
            ∀ q ∈ Ω₁, projF q =
              ∑ i : Fin (2 * d - 1), if i.1 < d then (α q i) ^ 2 else 0) :
    GoodChart d E π := by
  classical
  let g : E → ℂ := fun y => C.φ y k
  have hg : MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) g C.U := C.hol_coord k
  let src : Set (Hilb2Rel d E π) :=
    {Z | Support Z ⊆ C.U ∧ ∀ a : ℂ, ¬ ModEqLinear Z g g a 0}
  let tgt : Set (CSpace (2 * d - 1)) :=
    {p | ∀ w : ℂ, w ^ 2 = σOf p → cOf p + w • uOf p ∈ C.V}
  have htgt_open : IsOpen tgt := isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => by
    obtain ⟨S₁, _, _, hS₁, hp₀₁, _, _, _, hval, _⟩ :=
      cauchy_even_decomp C.open_V (differentiableOn_const (0 : ℂ)) isOpen_univ
        hc_diff.differentiableOn hu_diff.differentiableOn hσ_diff.differentiableOn
        (mem_univ p₀) hp₀
    exact Filter.mem_of_superset (hS₁.mem_nhds hp₀₁) fun p hp w hw => (hval p hp w hw).1
  let invF : CSpace (2 * d - 1) → Hilb2Rel d E π := fun p =>
    if hp : p ∈ tgt then
      mkLocalHilb hπ C k (cOf p) (uOf p) (σOf p) (huk p) hp (hfib2 p hp) (hfib0 p hp)
    else Z_def
  let toF : Hilb2Rel d E π → CSpace (2 * d - 1) := fun Z =>
    if hZ : Z ∈ src then
      let ex := extract_localHilb_params hπ C k hZ.1 hZ.2
      recP ex.choose ex.choose_spec.choose ex.choose_spec.choose_spec.choose
    else 0
  have htoF_eq : ∀ (c u : CSpace d) (σ : ℂ) (hk : u k = 1)
      (hin : ∀ w : ℂ, w ^ 2 = σ → c + w • u ∈ C.V)
      (hf2 : ∀ w : ℂ, w ^ 2 = σ → w ≠ 0 → π (C.ψ (c + w • u)) = π (C.ψ (c - w • u)))
      (hf0 : σ = 0 → fderiv ℂ (π ∘ C.ψ) c u = 0),
      toF (mkLocalHilb hπ C k c u σ hk hin hf2 hf0) = recP c u σ := by
    intro c u σ hk hin hf2 hf0
    have hZ : mkLocalHilb hπ C k c u σ hk hin hf2 hf0 ∈ src :=
      ⟨by rw [support_mkLocalHilb]; rintro _ ⟨w, hw, rfl⟩; exact C.maps_ψ (hin w hw),
        not_modEqLinear_coord_mkLocalHilb hπ C k c u σ hk hin hf2 hf0⟩
    simp only [toF, hZ, ↓reduceDIte]
    set ex := extract_localHilb_params hπ C k hZ.1 hZ.2
    obtain ⟨hk', hin', hf2', hf0', heq⟩ := ex.choose_spec.choose_spec.choose_spec
    obtain ⟨ec, eu, eσ⟩ := mkLocalHilb_inj hπ C k heq.symm
    exact _root_.congr (_root_.congr (congrArg recP ec) eu) eσ
  let pe : PartialEquiv (Hilb2Rel d E π) (CSpace (2 * d - 1)) :=
    { toFun := toF
      invFun := invF
      source := src
      target := tgt
      map_source' := fun Z hZ => by
        obtain ⟨c, u, σ, hk, hin, hf2, hf0, rfl⟩ := extract_localHilb_params hπ C k hZ.1 hZ.2
        rw [htoF_eq]
        obtain ⟨ec, eu, eσ⟩ := hrec_right c u σ hk hin hf2 hf0
        intro w hw; rw [ec, eu]; exact hin w (hw.trans eσ)
      map_target' := fun p hp => by
        dsimp only [invF]; rw [dif_pos hp]
        exact ⟨by rw [support_mkLocalHilb]; rintro _ ⟨w, hw, rfl⟩; exact C.maps_ψ (hp w hw),
          not_modEqLinear_coord_mkLocalHilb hπ C k _ _ _ _ _ _ _⟩
      left_inv' := fun Z hZ => by
        obtain ⟨c, u, σ, hk, hin, hf2, hf0, rfl⟩ := extract_localHilb_params hπ C k hZ.1 hZ.2
        rw [htoF_eq]
        obtain ⟨ec, eu, eσ⟩ := hrec_right c u σ hk hin hf2 hf0
        have hp : recP c u σ ∈ tgt := fun w hw => by rw [ec, eu]; exact hin w (hw.trans eσ)
        dsimp only [invF]; rw [dif_pos hp]
        revert hp; generalize recP c u σ = p at ec eu eσ
        subst ec; subst eu; subst eσ; intro _; rfl
      right_inv' := fun p hp => by
        dsimp only [invF]; rw [dif_pos hp, htoF_eq, hrec_left] }
  have hproj_on : ∀ p ∈ tgt, (hilbProj ∘ pe.symm) p = projF p := fun p hp => by
    change hilbProj (invF p) = projF p
    dsimp only [invF]; rw [dif_pos hp]
    set w : ℂ := (σOf p) ^ ((1 : ℂ) / 2)
    have hw : w ^ 2 = σOf p := by
      simp only [w, ← Complex.cpow_nat_mul]
      rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
    have hmem : C.ψ (cOf p + w • uOf p) ∈
        Support (mkLocalHilb hπ C k (cOf p) (uOf p) (σOf p) (huk p) hp (hfib2 p hp) (hfib0 p hp)) := by
      rw [support_mkLocalHilb]; exact ⟨w, hw, rfl⟩
    exact (hilbProj_eq_of_mem_support _ hmem).trans (hprojF_eq p hp w hw)
  refine
    { pe := pe
      open_target := htgt_open
      inv_family := fun p₀ hp₀ => by
        refine ⟨fun U hU hsub => ?_, tgt, C.U, g, htgt_open, hp₀, C.open_U, hg,
          fun p hp => ?_, fun U f hU hf p₁ hp₁ hsub => ?_⟩
        · let VU : Set (CSpace d) := C.V ∩ C.ψ ⁻¹' U
          have hVU : IsOpen VU := C.hol_ψ.continuousOn.isOpen_inter_preimage C.open_V hU
          have hin₀ : ∀ w : ℂ, w ^ 2 = σOf p₀ → cOf p₀ + w • uOf p₀ ∈ VU := fun w hw => by
            refine ⟨hp₀ w hw, hsub ?_⟩
            change C.ψ _ ∈ Support (invF p₀)
            dsimp only [invF]; rw [dif_pos hp₀, support_mkLocalHilb]; exact ⟨w, hw, rfl⟩
          obtain ⟨S₁, _, _, hS₁, hp₀₁, hS₁t, _, _, hval, _⟩ :=
            cauchy_even_decomp hVU (differentiableOn_const (0 : ℂ)) htgt_open
              hc_diff.differentiableOn hu_diff.differentiableOn hσ_diff.differentiableOn hp₀ hin₀
          refine ⟨S₁, hS₁, hp₀₁, fun p hp => ?_⟩
          change Support (invF p) ⊆ U
          dsimp only [invF]; rw [dif_pos hp.1, support_mkLocalHilb]
          rintro _ ⟨w, hw, rfl⟩; exact (hval p hp.2 w hw).1.2
        · change Support (invF p) ⊆ C.U ∧ ∀ a, ¬ ModEqLinear (invF p) g g a 0
          dsimp only [invF]; rw [dif_pos hp.1]
          exact ⟨by rw [support_mkLocalHilb]; rintro _ ⟨w, hw, rfl⟩; exact C.maps_ψ (hp.1 w hw),
            not_modEqLinear_coord_mkLocalHilb hπ C k _ _ _ _ _ _ _⟩
        · let VU : Set (CSpace d) := C.V ∩ C.ψ ⁻¹' U
          have hVU : IsOpen VU := C.hol_ψ.continuousOn.isOpen_inter_preimage C.open_V hU
          have hF : DifferentiableOn ℂ (f ∘ C.ψ) VU := C.comp_ψ_diff hf
          have hin₁ : ∀ w : ℂ, w ^ 2 = σOf p₁ → cOf p₁ + w • uOf p₁ ∈ VU := fun w hw => by
            refine ⟨hp₁.1 w hw, hsub ?_⟩
            change C.ψ _ ∈ Support (invF p₁)
            dsimp only [invF]; rw [dif_pos hp₁.1, support_mkLocalHilb]; exact ⟨w, hw, rfl⟩
          obtain ⟨S₁, A, B, hS₁, hp₁₁, hS₁t, hA, hB, hval, hzero⟩ :=
            cauchy_even_decomp hVU hF htgt_open
              hc_diff.differentiableOn hu_diff.differentiableOn hσ_diff.differentiableOn
              hp₁.1 hin₁
          have hck : DifferentiableOn ℂ (fun p => cOf p k) S₁ :=
            ((differentiable_pi.mp hc_diff) k).differentiableOn
          have hsub1 : tgt ∩ S₁ ⊆ S₁ := inter_subset_right
          refine ⟨S₁, fun p => A p - B p * cOf p k, B, hS₁, hp₁₁, hS₁t,
            (hA.sub (hB.mul hck)).mono hsub1, hB.mono hsub1, fun p hp => ?_⟩
          change ModEqLinear (invF p) g f _ _
          dsimp only [invF]; rw [dif_pos hp.1]
          exact modEqLinear_mkLocalHilb_of_cauchy hπ C k _ _ _ _ _ _ _ hU hf
            (fun w hw => ⟨(hval p hp.2 w hw).1.2, (hval p hp.2 w hw).2⟩) (hzero p hp.2)
      to_hol := fun {m S} hS {γ} hγ s₀ hs₀ hγ₀ => by
        obtain ⟨S', hS', hs₀', hS'S, hS'_src, hS'_exp⟩ :=
          family_change_gen hS hγ hs₀ C.open_U hg hγ₀.1 hγ₀.2
        obtain ⟨Ssq, αsq, βsq, hSsq, hs₀sq, hSsq', hαsq, hβsq, hmsq⟩ :=
          hS'_exp C.U (fun y => (g y) ^ 2) C.open_U (hg.pow 2) hγ₀.1
        have hcj : ∀ j : Fin d, ∃ (Sj : Set (CSpace m)) (αj βj : CSpace m → ℂ),
            IsOpen Sj ∧ s₀ ∈ Sj ∧ Sj ⊆ S' ∧
            DifferentiableOn ℂ αj Sj ∧ DifferentiableOn ℂ βj Sj ∧
            ∀ s ∈ Sj, ModEqLinear (γ s) g (fun y => C.φ y j) (αj s) (βj s) :=
          fun j => hS'_exp C.U (fun y => C.φ y j) C.open_U (C.hol_coord j) hγ₀.1
        choose Sj αj βj hSj hs₀j hSj' hαj hβj hmj using hcj
        let S_all : Set (CSpace m) := (S' ∩ Ssq) ∩ ⋂ j : Fin d, Sj j
        have hS_all : IsOpen S_all :=
          (hS'.inter hSsq).inter (isOpen_iInter_of_finite hSj)
        have hs₀_all : s₀ ∈ S_all := ⟨⟨hs₀', hs₀sq⟩, mem_iInter.mpr hs₀j⟩
        let ckS : CSpace m → ℂ := fun s => (2 : ℂ)⁻¹ * βsq s
        let σS : CSpace m → ℂ := fun s => αsq s + (ckS s) ^ 2
        let uS : CSpace m → CSpace d := fun s j => βj j s
        let cS : CSpace m → CSpace d := fun s j => αj j s + βj j s * ckS s
        have hckS : DifferentiableOn ℂ ckS S_all :=
          (hβsq.mono fun _ hs => hs.1.2).const_mul _
        have hσS : DifferentiableOn ℂ σS S_all :=
          (hαsq.mono fun _ hs => hs.1.2).add (hckS.pow 2)
        have huS : DifferentiableOn ℂ uS S_all :=
          differentiableOn_pi.mpr fun j => (hβj j).mono fun _ hs => (mem_iInter.mp hs.2) j
        have hcS : DifferentiableOn ℂ cS S_all :=
          differentiableOn_pi.mpr fun j =>
            ((hαj j).mono fun _ hs => (mem_iInter.mp hs.2) j).add
              (((hβj j).mono fun _ hs => (mem_iInter.mp hs.2) j).mul hckS)
        refine ⟨S_all, hS_all, hs₀_all, fun _ hs => hS'S hs.1.1,
          fun s hs => hS'_src s hs.1.1,
          (hrec_hol hcS huS hσS).congr fun s hs => ?_⟩
        have hsrc_s : γ s ∈ src := hS'_src s hs.1.1
        obtain ⟨c, u, σ, hk, hin, hf2, hf0, hZ⟩ :=
          extract_localHilb_params hπ C k hsrc_s.1 hsrc_s.2
        change toF (γ s) = recP (cS s) (uS s) (σS s)
        rw [hZ, htoF_eq]
        obtain ⟨h1, h2⟩ := mkLocalHilb_modEq_coords hπ C k c u σ hk hin hf2 hf0
        have msq := hmsq s hs.1.2; rw [hZ] at msq
        obtain ⟨esq, eck⟩ := modEqLinear_unique (hZ ▸ hsrc_s.2) h1 msq
        have hck_eq : ckS s = c k := by simp only [ckS, ← eck]; ring
        have hσ_eq : σS s = σ := by simp only [σS, ← esq, hck_eq]; ring
        have hu_eq : uS s = u := funext fun j => by
          have mj := hmj j s ((mem_iInter.mp hs.2) j); rw [hZ] at mj
          exact (modEqLinear_unique (hZ ▸ hsrc_s.2) (h2 j) mj).2.symm
        have hc_eq : cS s = c := funext fun j => by
          have mj := hmj j s ((mem_iInter.mp hs.2) j); rw [hZ] at mj
          obtain ⟨ea, eb⟩ := modEqLinear_unique (hZ ▸ hsrc_s.2) (h2 j) mj
          simp only [cS, ← ea, ← eb, hck_eq]; ring
        rw [hc_eq, hu_eq, hσ_eq]
      open_hit := fun {W} hW => isOpen_iff_mem_nhds.mpr fun p₀ ⟨hp₀, x₀, hx₀s, hx₀W⟩ => by
        change x₀ ∈ Support (invF p₀) at hx₀s
        dsimp only [invF] at hx₀s; rw [dif_pos hp₀, support_mkLocalHilb] at hx₀s
        obtain ⟨w₀, hw₀, rfl⟩ := hx₀s
        let VW : Set (CSpace d) := C.V ∩ C.ψ ⁻¹' W
        have hVW : IsOpen VW := C.hol_ψ.continuousOn.isOpen_inter_preimage C.open_V hW
        by_cases hσ0 : σOf p₀ = 0
        · have hw0 : w₀ = 0 := eq_zero_of_pow_eq_zero (hw₀.trans hσ0)
          subst hw0
          have hin₀ : ∀ w : ℂ, w ^ 2 = σOf p₀ → cOf p₀ + w • uOf p₀ ∈ VW := fun w hw => by
            have h0 : w = 0 := eq_zero_of_pow_eq_zero (hw.trans hσ0)
            subst h0; exact ⟨hp₀ 0 hw, hx₀W⟩
          obtain ⟨S₁, _, _, hS₁, hp₀₁, hS₁t, _, _, hval, _⟩ :=
            cauchy_even_decomp hVW (differentiableOn_const (0 : ℂ)) htgt_open
              hc_diff.differentiableOn hu_diff.differentiableOn hσ_diff.differentiableOn hp₀ hin₀
          refine Filter.mem_of_superset (hS₁.mem_nhds hp₀₁) fun p hp => ⟨hS₁t hp, ?_⟩
          set w : ℂ := (σOf p) ^ ((1 : ℂ) / 2)
          have hw : w ^ 2 = σOf p := by
            simp only [w, ← Complex.cpow_nat_mul]
            rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
          refine ⟨C.ψ (cOf p + w • uOf p), ?_, (hval p hp w hw).1.2⟩
          change _ ∈ Support (invF p)
          dsimp only [invF]; rw [dif_pos (hS₁t hp), support_mkLocalHilb]; exact ⟨w, hw, rfl⟩
        · obtain ⟨r, sq, hr, hsq, hsq0, hsqp⟩ := exists_hol_sqrt hσ0 hw₀
          let S₀ : Set (CSpace (2 * d - 1)) := tgt ∩ σOf ⁻¹' ball (σOf p₀) r
          have hS₀ : IsOpen S₀ := htgt_open.inter (isOpen_ball.preimage hσ_diff.continuous)
          let branch : CSpace (2 * d - 1) → CSpace d := fun p => cOf p + sq (σOf p) • uOf p
          have hbr_cont : ContinuousOn branch S₀ :=
            hc_diff.continuous.continuousOn.add
              ((hsq.continuousOn.comp hσ_diff.continuous.continuousOn fun _ hp => hp.2).smul
                hu_diff.continuous.continuousOn)
          let S₁ := S₀ ∩ branch ⁻¹' VW
          have hS₁ : IsOpen S₁ := hbr_cont.isOpen_inter_preimage hS₀ hVW
          have hp₀₁ : p₀ ∈ S₁ :=
            ⟨⟨hp₀, mem_ball_self hr⟩, by simp [branch, hsq0]; exact ⟨hp₀ w₀ hw₀, hx₀W⟩⟩
          refine Filter.mem_of_superset (hS₁.mem_nhds hp₀₁) fun p hp => ⟨hp.1.1, ?_⟩
          refine ⟨C.ψ (branch p), ?_, hp.2.2⟩
          change _ ∈ Support (invF p)
          dsimp only [invF]; rw [dif_pos hp.1.1, support_mkLocalHilb]
          exact ⟨sq (σOf p), (hsqp (σOf p) hp.1.2).1, rfl⟩
      proj_hol := hprojF_diff.differentiableOn.congr hproj_on
      crit_ok := fun p hp hcp => by
        have hev : (hilbProj ∘ pe.symm) =ᶠ[𝓝 p] projF :=
          eventually_of_mem (htgt_open.mem_nhds hp) hproj_on
        have hfp : fderiv ℂ projF p = 0 := hev.symm.fderiv_eq.trans hcp
        obtain ⟨hv0, Ω₁, Ω₂, α, β, o₁, o₂, m₁, sub₁, ap, bij, mb, li, ri, da, db, hnf⟩ :=
          hcrit tgt htgt_open p hp hfp
        exact ⟨(hproj_on p hp).trans hv0, Ω₁, Ω₂, α, β, o₁, o₂, m₁, sub₁, ap, bij, mb, li, ri,
          da, db, fun q hq => (hproj_on q (sub₁ hq)).trans (hnf q hq)⟩ }

/-- Type III chart: local Hilbert chart near a smooth point `q ≠ p₀` (using submersion chart `C`
with `π x = t₀ + C.φ x 0` and any index `k ≠ 0`). -/
noncomputable def submHilbGoodChart {d : ℕ} (hd : 3 ≤ d) {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (Z_def : Hilb2Rel d E π) (C : ChartData d E) (t₀ : ℂ)
    (hsubm : ∀ x ∈ C.U, π x = t₀ + C.φ x ⟨0, by omega⟩)
    (k : Fin d) (hk0 : k ≠ ⟨0, by omega⟩) : GoodChart d E π := by
  classical
  let i0 : Fin d := ⟨0, by omega⟩
  have hcard : Fintype.card {j : Fin d // j ≠ i0 ∧ j ≠ k} = d - 2 := by
    have hs : (Finset.univ.filter fun j : Fin d => j ≠ i0 ∧ j ≠ k) =
        (Finset.univ.erase k).erase i0 := by
      ext j; simp [and_comm]
    rw [Fintype.card_subtype, hs,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk0.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  let idx : {j : Fin d // j ≠ i0 ∧ j ≠ k} ≃ Fin (d - 2) := Fintype.equivFinOfCardEq hcard
  let cOf : CSpace (2 * d - 1) → CSpace d := fun p i => p ⟨i.1, by omega⟩
  let uOf : CSpace (2 * d - 1) → CSpace d := fun p j =>
    if h0 : j = i0 then 0
    else if hk : j = k then 1
    else p ⟨d + (idx ⟨j, h0, hk⟩).1, by omega⟩
  let σOf : CSpace (2 * d - 1) → ℂ := fun p => p ⟨2 * d - 2, by omega⟩
  let recP : CSpace d → CSpace d → ℂ → CSpace (2 * d - 1) := fun c u σ l =>
    if hl1 : l.1 < d then c ⟨l.1, hl1⟩
    else if hl2 : l.1 < 2 * d - 2 then u (idx.symm ⟨l.1 - d, by omega⟩).1
    else σ
  have hπψ : ∀ z ∈ C.V, π (C.ψ z) = t₀ + z i0 := fun z hz => by
    rw [hsubm _ (C.maps_ψ hz), C.right_inv z hz]
  have hu0 : ∀ p, uOf p i0 = 0 := fun p => by simp [uOf]
  refine buildLocalHilbGoodChart hπ Z_def C k cOf uOf σOf recP
    (differentiable_pi.mpr fun _ => differentiable_apply _)
    (differentiable_pi.mpr fun j => by
      by_cases h0 : j = i0
      · simp [uOf, h0]
      · by_cases hk : j = k
        · simp [uOf, hk]
        · simp only [uOf, h0, hk, ↓reduceDIte]; exact differentiable_apply _)
    (differentiable_apply _)
    (fun p => by dsimp only [uOf]; rw [dif_neg hk0, dif_pos rfl])
    (fun p => by
      ext l
      by_cases hl1 : l.1 < d
      · simp [recP, hl1, cOf]
      · by_cases hl2 : l.1 < 2 * d - 2
        · set sub := idx.symm ⟨l.1 - d, by omega⟩
          simp only [recP, hl1, hl2, ↓reduceDIte]
          dsimp only [uOf]; rw [dif_neg sub.2.1, dif_neg sub.2.2]
          have hidx : idx sub = ⟨l.1 - d, by omega⟩ := idx.apply_symm_apply _
          congr 1; exact Fin.ext (by change d + (idx sub).1 = l.1; rw [hidx]; dsimp only; omega)
        · simp only [recP, hl1, hl2, ↓reduceDIte, σOf]
          have hl_lt := l.2; congr 1; exact Fin.ext (by dsimp only; omega))
    (fun {m S c u σ} hc hu hσ => differentiableOn_pi.mpr fun l => by
      by_cases hl1 : l.1 < d
      · simp only [recP, hl1, ↓reduceDIte]
        exact (differentiable_apply _).comp_differentiableOn hc
      · by_cases hl2 : l.1 < 2 * d - 2
        · simp only [recP, hl1, hl2, ↓reduceDIte]
          exact (differentiable_apply _).comp_differentiableOn hu
        · simp only [recP, hl1, hl2, ↓reduceDIte]; exact hσ)
    (fun p hp w hw _ => by
      have hm : cOf p - w • uOf p ∈ C.V := by
        simpa [sub_eq_add_neg, neg_smul] using hp (-w) (by rw [neg_sq, hw])
      rw [hπψ _ (hp w hw), hπψ _ hm]; simp [hu0 p])
    (fun p hp hσ => by
      have hcV : cOf p ∈ C.V := by simpa using hp 0 (by simp [hσ])
      have hev : (π ∘ C.ψ) =ᶠ[𝓝 (cOf p)] fun z : CSpace d => t₀ + z i0 :=
        eventually_of_mem (C.open_V.mem_nhds hcV) hπψ
      rw [((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
        i0).hasFDerivAt.const_add t₀ |>.congr_of_eventuallyEq hev).fderiv]
      simp [hu0 p])
    (fun c u σ huk hin hf2 hf0 => by
      have hui0 : u i0 = 0 := by
        by_cases hσ : σ = 0
        · have hcV : c ∈ C.V := by simpa using hin 0 (by simp [hσ])
          have hev : (π ∘ C.ψ) =ᶠ[𝓝 c] fun z : CSpace d => t₀ + z i0 :=
            eventually_of_mem (C.open_V.mem_nhds hcV) hπψ
          have h0 := hf0 hσ
          rw [((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
            i0).hasFDerivAt.const_add t₀ |>.congr_of_eventuallyEq hev).fderiv] at h0
          exact h0
        · set w : ℂ := σ ^ ((1 : ℂ) / 2)
          have hw : w ^ 2 = σ := by
            simp only [w, ← Complex.cpow_nat_mul]
            rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
          have hw0 : w ≠ 0 := fun h0 => hσ (by rw [← hw, h0, zero_pow two_ne_zero])
          have hm : c - w • u ∈ C.V := by
            simpa [sub_eq_add_neg, neg_smul] using hin (-w) (by rw [neg_sq, hw])
          have he := hf2 w hw hw0
          rw [hπψ _ (hin w hw), hπψ _ hm] at he
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
          exact (mul_eq_zero.mp (show (2 * w) * u i0 = 0 by linear_combination he)).resolve_left
            (mul_ne_zero two_ne_zero hw0)
      refine ⟨?_, ?_, ?_⟩
      · ext i; simp [cOf, recP, i.2]
      · ext j
        by_cases h0 : j = i0
        · subst h0; simp [uOf, hui0]
        · by_cases hk : j = k
          · subst hk; simp [uOf, h0, huk]
          · have h1 : ¬ (d + (idx ⟨j, h0, hk⟩).1 < d) := by omega
            have h2 : d + (idx ⟨j, h0, hk⟩).1 < 2 * d - 2 := by omega
            simp only [uOf, h0, hk, ↓reduceDIte, recP, h1, h2]
            have hsym : idx.symm ⟨d + (idx ⟨j, h0, hk⟩).1 - d, by omega⟩ = ⟨j, h0, hk⟩ := by
              rw [show (⟨d + (idx ⟨j, h0, hk⟩).1 - d, _⟩ : Fin (d - 2)) = idx ⟨j, h0, hk⟩ from
                Fin.ext (by dsimp only; omega), idx.symm_apply_apply]
            rw [hsym]
      · have h1 : ¬ (2 * d - 2 < d) := by omega
        simp [σOf, recP, h1])
    (fun p => t₀ + p ⟨0, by omega⟩)
    ((differentiable_apply _).const_add t₀)
    (fun p hp w hw => by rw [hπψ _ (hp w hw)]; simp [cOf, hu0 p, i0])
    (fun _ _ p _ hfp => by
      exfalso
      have hfd := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2 * d - 1) => ℂ)
        ⟨0, by omega⟩).hasFDerivAt (x := p)).const_add t₀
      have h1 := congrArg (fun L => L (Pi.single ⟨0, by omega⟩ (1 : ℂ)))
        (hfd.fderiv.symm.trans hfp)
      simp at h1)

/-- Closed-form local biholomorphic quadratic normal form around any critical point of
`p ↦ phiModel (d - 1) (c' p) (u' p) (σ p)` on an open subset `tgt ⊆ ℂ^(2d - 1)`. -/
lemma phiModel_normal_form {d : ℕ} (hd : 3 ≤ d)
    {tgt : Set (CSpace (2 * d - 1))} (htgt : IsOpen tgt)
    {p₀ : CSpace (2 * d - 1)} (hp₀ : p₀ ∈ tgt)
    (hfp : fderiv ℂ (fun p : CSpace (2 * d - 1) =>
      phiModel (d - 1) (fun i => p ⟨i.1, by omega⟩)
        (fun i => p ⟨d - 1 + i.1, by omega⟩) (p ⟨2 * d - 2, by omega⟩)) p₀ = 0) :
    let F : CSpace (2 * d - 1) → ℂ := fun p =>
      phiModel (d - 1) (fun i => p ⟨i.1, by omega⟩)
        (fun i => p ⟨d - 1 + i.1, by omega⟩) (p ⟨2 * d - 2, by omega⟩)
    F p₀ = 0 ∧
      ∃ (Ω₁ Ω₂ : Set (CSpace (2 * d - 1)))
        (α β : CSpace (2 * d - 1) → CSpace (2 * d - 1)),
        IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ p₀ ∈ Ω₁ ∧ Ω₁ ⊆ tgt ∧ α p₀ = 0 ∧
        BijOn α Ω₁ Ω₂ ∧ MapsTo β Ω₂ Ω₁ ∧
        (∀ q ∈ Ω₁, β (α q) = q) ∧ (∀ w ∈ Ω₂, α (β w) = w) ∧
        DifferentiableOn ℂ α Ω₁ ∧ DifferentiableOn ℂ β Ω₂ ∧
        ∀ q ∈ Ω₁, F q =
          ∑ i : Fin (2 * d - 1), if i.1 < d then (α q i) ^ 2 else 0 := by
  intro F
  let r : ℕ := d - 1
  let cP : CSpace (2 * d - 1) → Fin r → ℂ := fun p i => p ⟨i.1, by omega⟩
  let uP : CSpace (2 * d - 1) → Fin r → ℂ := fun p i => p ⟨d - 1 + i.1, by omega⟩
  let σP : CSpace (2 * d - 1) → ℂ := fun p => p ⟨2 * d - 2, by omega⟩
  -- Compute coordinate derivatives of F at p₀ via HasFDerivAt
  have hF_fd : ∀ p : CSpace (2 * d - 1),
      let Lc := ∑ i : Fin r, (2 * ((∑ j : Fin r, cP p j * uP p j) * uP p i + cP p i)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2 * d - 1) => ℂ) ⟨i.1, by omega⟩
      let Lu := ∑ i : Fin r, (2 * ((∑ j : Fin r, cP p j * uP p j) * cP p i + σP p * uP p i)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2 * d - 1) => ℂ)
          ⟨d - 1 + i.1, by omega⟩
      let Lσ := (1 + ∑ i : Fin r, (uP p i) ^ 2) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2 * d - 1) => ℂ)
          ⟨2 * d - 2, by omega⟩
      HasFDerivAt F (Lc + Lu + Lσ) p := fun p => by
    let pr : Fin (2 * d - 1) → CSpace (2 * d - 1) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2 * d - 1) => ℂ)
    have hcu : HasFDerivAt (fun q => ∑ i : Fin r, cP q i * uP q i)
        (∑ i : Fin r, (cP p i • pr ⟨d - 1 + i.1, by omega⟩ + uP p i • pr ⟨i.1, by omega⟩)) p :=
      HasFDerivAt.fun_sum fun i _ =>
        ((pr ⟨i.1, by omega⟩).hasFDerivAt).mul ((pr ⟨d - 1 + i.1, by omega⟩).hasFDerivAt)
    have hc2 : HasFDerivAt (fun q => ∑ i : Fin r, (cP q i) ^ 2)
        (∑ i : Fin r, (2 * cP p i) • pr ⟨i.1, by omega⟩) p :=
      HasFDerivAt.fun_sum fun i _ =>
        (((pr ⟨i.1, by omega⟩).hasFDerivAt (x := p)).pow 2).congr_fderiv
          (by ext v; simp [pr, cP])
    have hu2 : HasFDerivAt (fun q => 1 + ∑ i : Fin r, (uP q i) ^ 2)
        (∑ i : Fin r, (2 * uP p i) • pr ⟨d - 1 + i.1, by omega⟩) p :=
      (HasFDerivAt.fun_sum fun i _ =>
        (((pr ⟨d - 1 + i.1, by omega⟩).hasFDerivAt (x := p)).pow 2).congr_fderiv
          (by ext v; simp [pr, uP])).const_add 1
    have htot := ((hcu.pow 2).add hc2).add (((pr ⟨2 * d - 2, by omega⟩).hasFDerivAt).mul hu2)
    refine htot.congr_fderiv ?_
    ext v
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, pr,
      smul_eq_mul, nsmul_eq_mul, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    set S : ℂ := ∑ j : Fin r, cP p j * uP p j
    have hA : ((2 : ℕ) : ℂ) * S *
          (∑ x : Fin r, (cP p x * v ⟨d - 1 + x.1, by omega⟩ + uP p x * v ⟨x.1, by omega⟩)) +
        (∑ x : Fin r, 2 * cP p x * v ⟨x.1, by omega⟩) +
        p ⟨2 * d - 2, by omega⟩ * (∑ x : Fin r, 2 * uP p x * v ⟨d - 1 + x.1, by omega⟩) =
        (∑ x : Fin r, 2 * (S * uP p x + cP p x) * v ⟨x.1, by omega⟩) +
        (∑ x : Fin r, 2 * (S * cP p x + σP p * uP p x) * v ⟨d - 1 + x.1, by omega⟩) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, σP]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    linear_combination hA
  have h0eq := (hF_fd p₀).fderiv.symm.trans hfp
  have hdσ : 1 + ∑ i : Fin r, (uP p₀ i) ^ 2 = 0 := by
    have h := congrArg (fun L => L (Pi.single ⟨2 * d - 2, by omega⟩ (1 : ℂ))) h0eq
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      zero_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h
    have hc0 : ∀ i : Fin r, (Pi.single (M := fun _ : Fin (2 * d - 1) => ℂ)
        ⟨2 * d - 2, by omega⟩ (1 : ℂ)) ⟨i.1, by omega⟩ = 0 :=
      fun i => (by rw [Pi.single_apply, if_neg]; intro e; have : i.1 < d - 1 := i.2; have h1 := congrArg Fin.val e; dsimp only at h1; omega)
    have hu0 : ∀ i : Fin r, (Pi.single (M := fun _ : Fin (2 * d - 1) => ℂ)
        ⟨2 * d - 2, by omega⟩ (1 : ℂ)) ⟨d - 1 + i.1, by omega⟩ = 0 :=
      fun i => (by rw [Pi.single_apply, if_neg]; intro e; have : i.1 < d - 1 := i.2; have h1 := congrArg Fin.val e; dsimp only at h1; omega)
    simpa [hc0, hu0] using h
  have hdc : ∀ i : Fin r, 2 * ((∑ j : Fin r, cP p₀ j * uP p₀ j) * uP p₀ i + cP p₀ i) = 0 :=
    fun i => by
      have h := congrArg (fun L => L (Pi.single ⟨i.1, by omega⟩ (1 : ℂ))) h0eq
      simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        zero_apply, smul_eq_mul] at h
      have hu0 : ∀ l : Fin r, (Pi.single (M := fun _ : Fin (2 * d - 1) => ℂ)
          ⟨i.1, by omega⟩ (1 : ℂ)) ⟨d - 1 + l.1, by omega⟩ = 0 :=
        fun l => (by rw [Pi.single_apply, if_neg]; intro e; have : i.1 < d - 1 := i.2; have : l.1 < d - 1 := l.2; have h1 := congrArg Fin.val e; dsimp only at h1; omega)
      have hσ0 : (Pi.single (M := fun _ : Fin (2 * d - 1) => ℂ)
          ⟨i.1, by omega⟩ (1 : ℂ)) ⟨2 * d - 2, by omega⟩ = 0 :=
        (by rw [Pi.single_apply, if_neg]; intro e; have : i.1 < d - 1 := i.2; have h1 := congrArg Fin.val e; dsimp only at h1; omega)
      simp only [hu0, hσ0, mul_zero, Finset.sum_const_zero, add_zero] at h
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro l _ hli
        rw [Pi.single_eq_of_ne (fun e => hli (Fin.ext (by simpa using congrArg Fin.val e))), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdu : ∀ i : Fin r, 2 * ((∑ j : Fin r, cP p₀ j * uP p₀ j) * cP p₀ i + σP p₀ * uP p₀ i) = 0 :=
    fun i => by
      have h := congrArg (fun L => L (Pi.single ⟨d - 1 + i.1, by omega⟩ (1 : ℂ))) h0eq
      simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        zero_apply, smul_eq_mul] at h
      have hc0 : ∀ l : Fin r, (Pi.single (M := fun _ : Fin (2 * d - 1) => ℂ)
          ⟨d - 1 + i.1, by omega⟩ (1 : ℂ)) ⟨l.1, by omega⟩ = 0 :=
        fun l => (by rw [Pi.single_apply, if_neg]; intro e; have : i.1 < d - 1 := i.2; have : l.1 < d - 1 := l.2; have h1 := congrArg Fin.val e; dsimp only at h1; omega)
      have hσ0 : (Pi.single (M := fun _ : Fin (2 * d - 1) => ℂ)
          ⟨d - 1 + i.1, by omega⟩ (1 : ℂ)) ⟨2 * d - 2, by omega⟩ = 0 :=
        (by rw [Pi.single_apply, if_neg]; intro e; have : i.1 < d - 1 := i.2; have h1 := congrArg Fin.val e; dsimp only at h1; omega)
      simp only [hc0, hσ0, mul_zero, Finset.sum_const_zero, zero_add, add_zero] at h
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro l _ hli
        rw [Pi.single_eq_of_ne (fun e => hli (Fin.ext (by
          have := congrArg Fin.val e; dsimp at this; omega))), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  obtain ⟨⟨m, hum⟩, hci, hσL, hval0⟩ := phiModel_crit hdσ hdc hdu
  refine ⟨hval0, ?_⟩
  -- Split Fin r into `m` and `Fin (d - 2)` via equivalence `rest : Fin (d - 2) ≃ {i : Fin r // i ≠ m}`
  let s : ℕ := d - 2
  have hrcard : Fintype.card {i : Fin r // i ≠ m} = s := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
  let rest : Fin s ≃ {i : Fin r // i ≠ m} := (Fintype.equivFinOfCardEq hrcard).symm
  have hsplit : ∀ f : Fin r → ℂ, (∑ i : Fin r, f i) = f m + ∑ j : Fin s, f (rest j).1 := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]; congr 1
    symm
    exact Finset.sum_bij (fun j _ => (rest j).1)
      (fun j _ => Finset.mem_erase.mpr ⟨(rest j).2, Finset.mem_univ _⟩)
      (fun a _ b _ h => rest.injective (Subtype.ext h))
      (fun i hi => ⟨rest.symm ⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _,
        by simp⟩) (fun _ _ => rfl)
  -- Holomorphic branch of `γ = √(1 + ∑_j u'_j²)` with `1 + γ ≠ 0`
  let Qfn : (Fin s → ℂ) → ℂ := fun u' => 1 + ∑ j : Fin s, (u' j) ^ 2
  let u'₀ : Fin s → ℂ := fun j => uP p₀ (rest j).1
  set u₀₀ : ℂ := uP p₀ m
  set c₀₀ : ℂ := cP p₀ m
  set q₀ : ℂ := Qfn u'₀
  have hq₀_eq : q₀ = -u₀₀ ^ 2 := by
    have := hdσ; rw [hsplit (fun i => (uP p₀ i) ^ 2)] at this
    change 1 + (u₀₀ ^ 2 + ∑ j : Fin s, (u'₀ j) ^ 2) = 0 at this
    change 1 + ∑ j : Fin s, (u'₀ j) ^ 2 = -u₀₀ ^ 2
    linear_combination this
  have hq₀_ne : q₀ ≠ 0 := by rw [hq₀_eq]; exact neg_ne_zero.mpr (pow_ne_zero 2 hum)
  -- Choose `γ₀` with `γ₀ ^ 2 = q₀` and `1 + γ₀ ≠ 0`
  have hex_γ₀ : ∃ γ₀ : ℂ, γ₀ ^ 2 = q₀ ∧ 1 + γ₀ ≠ 0 := by
    let g₁ : ℂ := q₀ ^ ((1 : ℂ) / 2)
    have hg₁ : g₁ ^ 2 = q₀ := by
      simp only [g₁, ← Complex.cpow_nat_mul]
      rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
    by_cases h1 : 1 + g₁ ≠ 0
    · exact ⟨g₁, hg₁, h1⟩
    · refine ⟨-g₁, by rw [neg_sq, hg₁], ?_⟩
      have : g₁ = -1 := by linear_combination not_not.mp h1
      rw [this]; norm_num
  obtain ⟨γ₀, hγ₀_sq, hγ₀_1⟩ := hex_γ₀
  obtain ⟨rγ, sqγ, hrγ, hsqγ_diff, hsqγ0, hsqγ⟩ := exists_hol_sqrt hq₀_ne hγ₀_sq
  -- Holomorphic branch of `sqU` around `u₀₀ ^ 2 = -q₀` with `sqU (u₀₀ ^ 2) = u₀₀`
  obtain ⟨ru, sqU, hru, hsqU_diff, hsqU0, hsqU⟩ :=
    exists_hol_sqrt (pow_ne_zero 2 hum) (rfl : u₀₀ ^ 2 = u₀₀ ^ 2)
  -- Define closed-form forward map `α` and closed-form inverse map `β`!
  let α : CSpace (2 * d - 1) → CSpace (2 * d - 1) := fun p =>
    let c₀ := cP p m
    let u₀ := uP p m
    let c' : Fin s → ℂ := fun j => cP p (rest j).1
    let u' : Fin s → ℂ := fun j => uP p (rest j).1
    let σ := σP p
    let γ := sqγ (Qfn u')
    let v : Fin s → ℂ := fun j => c' j * u₀ - c₀ * u' j
    let Y : ℂ := u₀ ^ 2 + Qfn u'
    let Xt : ℂ := σ + c₀ ^ 2 + (∑ j : Fin s, (c' j) ^ 2) - (∑ j : Fin s, (v j) ^ 2) / u₀ ^ 2
    let z₀ : ℂ := (Xt + Y) / 2
    let z₁ : ℂ := (Xt - Y) / (2 * Complex.I)
    let uv : ℂ := ∑ j : Fin s, u' j * v j
    let z' : Fin s → ℂ := fun j => (v j + uv / (1 + γ) * u' j) / u₀
    fun l =>
      if l.1 = 0 then z₀
      else if l.1 = 1 then z₁
      else if hl : l.1 < d then z' ⟨l.1 - 2, by omega⟩
      else if l.1 = d then c₀ - c₀₀
      else u' ⟨l.1 - d - 1, by omega⟩ - u'₀ ⟨l.1 - d - 1, by omega⟩
  let β : CSpace (2 * d - 1) → CSpace (2 * d - 1) := fun w =>
    let z₀ := w ⟨0, by omega⟩
    let z₁ := w ⟨1, by omega⟩
    let z' : Fin s → ℂ := fun j => w ⟨j.1 + 2, by omega⟩
    let c₀ := w ⟨d, by omega⟩ + c₀₀
    let u' : Fin s → ℂ := fun j => w ⟨d + 1 + j.1, by omega⟩ + u'₀ j
    let Y := z₀ - Complex.I * z₁
    let Xt := z₀ + Complex.I * z₁
    let u₀ := sqU (Y - Qfn u')
    let γ := sqγ (Qfn u')
    let uz := ∑ j : Fin s, u' j * z' j
    let v_rec : Fin s → ℂ := fun j => u₀ * (z' j - uz / (γ * (1 + γ)) * u' j)
    let c' : Fin s → ℂ := fun j => (v_rec j + c₀ * u' j) / u₀
    let σ := Xt - c₀ ^ 2 - (∑ j : Fin s, (c' j) ^ 2) + (∑ j : Fin s, (v_rec j) ^ 2) / u₀ ^ 2
    fun l =>
      if hl1 : l.1 < d - 1 then
        let i : Fin r := ⟨l.1, hl1⟩
        if him : i = m then c₀ else c' (rest.symm ⟨i, him⟩)
      else if hl2 : l.1 < 2 * d - 2 then
        let i : Fin r := ⟨l.1 - (d - 1), by omega⟩
        if him : i = m then u₀ else u' (rest.symm ⟨i, him⟩)
      else σ
  -- Domain `Ω₀` where `α` is well-defined and holomorphic and `u₀ = sqU (u₀ ^ 2)`:
  let u'Of : CSpace (2 * d - 1) → Fin s → ℂ := fun p j => uP p (rest j).1
  have hQ_diff : Differentiable ℂ (fun p => Qfn (u'Of p)) := by
    change Differentiable ℂ (fun p : CSpace (2 * d - 1) => (1 : ℂ) + ∑ j : Fin s, (uP p (rest j).1) ^ 2)
    exact (Differentiable.fun_sum fun j _ => (differentiable_apply _).pow 2).const_add 1
  let Ω_pre : Set (CSpace (2 * d - 1)) :=
    (tgt ∩ {p | Qfn (u'Of p) ∈ ball q₀ rγ}) ∩ {p | (uP p m) ^ 2 ∈ ball (u₀₀ ^ 2) ru}
  have huPm_cont : Continuous (fun p : CSpace (2 * d - 1) => uP p m) :=
    continuous_apply (⟨d - 1 + m.1, by omega⟩ : Fin (2 * d - 1))
  have hΩ_pre : IsOpen Ω_pre :=
    (htgt.inter (isOpen_ball.preimage hQ_diff.continuous)).inter
      (isOpen_ball.preimage (huPm_cont.pow 2))
  have hγ_cont : ContinuousOn (fun p => 1 + sqγ (Qfn (u'Of p))) Ω_pre :=
    continuousOn_const.add
      (hsqγ_diff.continuousOn.comp hQ_diff.continuous.continuousOn fun _ hp => hp.1.2)
  have hu_match_cont : ContinuousOn (fun p => sqU ((uP p m) ^ 2) - uP p m) Ω_pre :=
    (hsqU_diff.continuousOn.comp ((continuous_apply _).pow 2).continuousOn
      fun _ hp => hp.2).sub (continuous_apply _).continuousOn
  -- Notice `sqU (u² ) = ± u`; at `p₀` it equals `u₀₀ ≠ 0`, so `‖sqU(u²) - u‖ < ‖u‖` forces `sqU(u²) = u`!
  let Ω₁ : Set (CSpace (2 * d - 1)) :=
    (Ω_pre ∩ {p | 1 + sqγ (Qfn (u'Of p)) ≠ 0}) ∩
      {p | uP p m ≠ 0 ∧ ‖sqU ((uP p m) ^ 2) - uP p m‖ < ‖uP p m‖}
  have hΩ₁ : IsOpen Ω₁ := by
    refine isOpen_iff_mem_nhds.mpr fun p ⟨⟨hp, hγne⟩, hune, hlt⟩ => ?_
    have ho1 : IsOpen (Ω_pre ∩ {q | 1 + sqγ (Qfn (u'Of q)) ≠ 0}) :=
      hγ_cont.isOpen_inter_preimage hΩ_pre isOpen_ne
    have ho2 : IsOpen {q : CSpace (2 * d - 1) | uP q m ≠ 0} :=
      isOpen_ne.preimage huPm_cont
    have hc : ContinuousAt (fun q => ‖uP q m‖ - ‖sqU ((uP q m) ^ 2) - uP q m‖) p :=
      huPm_cont.norm.continuousAt.sub
        ((hu_match_cont.norm p hp).continuousAt (hΩ_pre.mem_nhds hp))
    filter_upwards [ho1.mem_nhds ⟨hp, hγne⟩, ho2.mem_nhds hune,
      hc.eventually (lt_mem_nhds (sub_pos.mpr hlt))] with q hq1 hq2 hq3
    exact ⟨hq1, hq2, sub_pos.mp hq3⟩
  have hp₀_pre : p₀ ∈ Ω_pre := ⟨⟨hp₀, mem_ball_self hrγ⟩, mem_ball_self hru⟩
  have hp₀_Ω₁ : p₀ ∈ Ω₁ :=
    ⟨⟨hp₀_pre, by show 1 + sqγ q₀ ≠ 0; rwa [hsqγ0]⟩, hum,
      by simp [u₀₀, hsqU0, norm_pos_iff.mpr hum]⟩
  have hsqU_eq : ∀ p ∈ Ω₁, sqU ((uP p m) ^ 2) = uP p m := fun p hp => by
    have hsq := (hsqU _ hp.1.1.2).1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      have hlt := hp.2.2
      rw [h, show -uP p m - uP p m = -(2 : ℂ) * uP p m from by ring,
        norm_mul, norm_neg, Complex.norm_two] at hlt
      linarith [norm_pos_iff.mpr hp.2.1]
  -- Domain `W_dom` where `β` is well-defined and holomorphic:
  let u'W : CSpace (2 * d - 1) → Fin s → ℂ := fun w j => w ⟨d + 1 + j.1, by omega⟩ + u'₀ j
  let YW : CSpace (2 * d - 1) → ℂ := fun w => w ⟨0, by omega⟩ - Complex.I * w ⟨1, by omega⟩
  have hQW_diff : Differentiable ℂ (fun w => Qfn (u'W w)) :=
    (Differentiable.fun_sum fun j _ =>
      ((differentiable_apply _).add_const (u'₀ j)).pow 2).const_add 1
  have hYW_diff : Differentiable ℂ YW :=
    (differentiable_apply _).sub ((differentiable_apply _).const_mul Complex.I)
  let W_pre : Set (CSpace (2 * d - 1)) :=
    {w | Qfn (u'W w) ∈ ball q₀ rγ} ∩ {w | YW w - Qfn (u'W w) ∈ ball (u₀₀ ^ 2) ru}
  have hW_pre : IsOpen W_pre :=
    (isOpen_ball.preimage hQW_diff.continuous).inter
      (isOpen_ball.preimage (hYW_diff.sub hQW_diff).continuous)
  let W_dom : Set (CSpace (2 * d - 1)) :=
    W_pre ∩ {w | 1 + sqγ (Qfn (u'W w)) ≠ 0}
  have hW_dom : IsOpen W_dom :=
    (continuousOn_const.add (hsqγ_diff.continuousOn.comp hQW_diff.continuous.continuousOn
      fun _ hw => hw.1)).isOpen_inter_preimage hW_pre isOpen_ne
  -- Differentiability of `α` on `Ω₁` and `β` on `W_dom`:
  have hdiv_diff : ∀ {S : Set (CSpace (2 * d - 1))} {f g : CSpace (2 * d - 1) → ℂ},
      DifferentiableOn ℂ f S → DifferentiableOn ℂ g S → (∀ x ∈ S, g x ≠ 0) →
      DifferentiableOn ℂ (fun x => f x / g x) S := fun hf hg hne x hx =>
    ((hf x hx).mul ((differentiableAt_inv (hne x hx)).comp_differentiableWithinAt x (hg x hx))).congr
      (fun _ _ => div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
  have hα_diff : DifferentiableOn ℂ α Ω₁ := by
    have hc₀ : DifferentiableOn ℂ (fun p => cP p m) Ω₁ := (differentiable_apply _).differentiableOn
    have hu₀ : DifferentiableOn ℂ (fun p => uP p m) Ω₁ := (differentiable_apply _).differentiableOn
    have hu₀_ne : ∀ p ∈ Ω₁, uP p m ≠ 0 := fun _ hp => hp.2.1
    have hc' : ∀ j : Fin s, DifferentiableOn ℂ (fun p => cP p (rest j).1) Ω₁ :=
      fun _ => (differentiable_apply _).differentiableOn
    have hu' : ∀ j : Fin s, DifferentiableOn ℂ (fun p => uP p (rest j).1) Ω₁ :=
      fun _ => (differentiable_apply _).differentiableOn
    have hσd : DifferentiableOn ℂ σP Ω₁ := (differentiable_apply _).differentiableOn
    have hγd : DifferentiableOn ℂ (fun p => sqγ (Qfn (u'Of p))) Ω₁ :=
      hsqγ_diff.comp hQ_diff.differentiableOn fun _ hp => hp.1.1.1.2
    have hv : ∀ j : Fin s,
        DifferentiableOn ℂ (fun p => cP p (rest j).1 * uP p m - cP p m * uP p (rest j).1) Ω₁ :=
      fun j => ((hc' j).mul hu₀).sub (hc₀.mul (hu' j))
    have hY : DifferentiableOn ℂ (fun p => (uP p m) ^ 2 + Qfn (u'Of p)) Ω₁ :=
      (hu₀.pow 2).add hQ_diff.differentiableOn
    have hXt : DifferentiableOn ℂ (fun p =>
        σP p + (cP p m) ^ 2 + (∑ j : Fin s, (cP p (rest j).1) ^ 2) -
          (∑ j : Fin s, (cP p (rest j).1 * uP p m - cP p m * uP p (rest j).1) ^ 2) /
            (uP p m) ^ 2) Ω₁ :=
      ((hσd.add (hc₀.pow 2)).add (DifferentiableOn.fun_sum fun j _ => (hc' j).pow 2)).sub
        (hdiv_diff (DifferentiableOn.fun_sum fun j _ => (hv j).pow 2) (hu₀.pow 2)
          fun p hp => pow_ne_zero 2 (hu₀_ne p hp))
    have huv : DifferentiableOn ℂ (fun p =>
        ∑ j : Fin s, uP p (rest j).1 * (cP p (rest j).1 * uP p m - cP p m * uP p (rest j).1)) Ω₁ :=
      DifferentiableOn.fun_sum fun j _ => (hu' j).mul (hv j)
    have hz' : ∀ j : Fin s, DifferentiableOn ℂ (fun p =>
        ((cP p (rest j).1 * uP p m - cP p m * uP p (rest j).1) +
          (∑ l : Fin s, uP p (rest l).1 * (cP p (rest l).1 * uP p m - cP p m * uP p (rest l).1)) /
            (1 + sqγ (Qfn (u'Of p))) * uP p (rest j).1) / uP p m) Ω₁ :=
      fun j => hdiv_diff
        ((hv j).add ((hdiv_diff huv ((differentiableOn_const 1).add hγd) fun _ hp => hp.1.2).mul
          (hu' j))) hu₀ hu₀_ne
    refine differentiableOn_pi.mpr fun l => ?_
    by_cases h0 : l.1 = 0
    · simp only [α, h0, ↓reduceIte]
      exact hdiv_diff (hXt.add hY) (differentiableOn_const 2) fun _ _ => two_ne_zero
    · by_cases h1 : l.1 = 1
      · simp only [α, h1, show (1 : ℕ) ≠ 0 from one_ne_zero, ↓reduceIte]
        exact hdiv_diff (hXt.sub hY) (differentiableOn_const _)
          fun _ _ => mul_ne_zero two_ne_zero Complex.I_ne_zero
      · by_cases hld : l.1 < d
        · dsimp only [α]; simp_rw [if_neg h0, if_neg h1, dif_pos hld]
          exact hz' ⟨l.1 - 2, by omega⟩
        · by_cases hld2 : l.1 = d
          · dsimp only [α]; simp_rw [if_neg h0, if_neg h1, dif_neg hld, if_pos hld2]
            exact hc₀.sub_const c₀₀
          · dsimp only [α]; simp_rw [if_neg h0, if_neg h1, dif_neg hld, if_neg hld2]
            exact (hu' ⟨l.1 - d - 1, by omega⟩).sub_const _
  have hβ_diff : DifferentiableOn ℂ β W_dom := by
    have hz₀ : DifferentiableOn ℂ (fun w : CSpace (2 * d - 1) => w ⟨0, by omega⟩) W_dom :=
      (differentiable_apply _).differentiableOn
    have hz₁ : DifferentiableOn ℂ (fun w : CSpace (2 * d - 1) => w ⟨1, by omega⟩) W_dom :=
      (differentiable_apply _).differentiableOn
    have hz' : ∀ j : Fin s, DifferentiableOn ℂ
        (fun w : CSpace (2 * d - 1) => w ⟨j.1 + 2, by omega⟩) W_dom :=
      fun _ => (differentiable_apply _).differentiableOn
    have hc₀ : DifferentiableOn ℂ
        (fun w : CSpace (2 * d - 1) => w ⟨d, by omega⟩ + c₀₀) W_dom :=
      (differentiable_apply _).differentiableOn.add_const c₀₀
    have hu' : ∀ j : Fin s, DifferentiableOn ℂ (fun w => u'W w j) W_dom :=
      fun j => (differentiable_apply _).differentiableOn.add_const (u'₀ j)
    have hXt : DifferentiableOn ℂ
        (fun w : CSpace (2 * d - 1) => w ⟨0, by omega⟩ + Complex.I * w ⟨1, by omega⟩) W_dom :=
      hz₀.add (hz₁.const_mul Complex.I)
    have hu₀ : DifferentiableOn ℂ (fun w => sqU (YW w - Qfn (u'W w))) W_dom :=
      hsqU_diff.comp (hYW_diff.sub hQW_diff).differentiableOn fun _ hw => hw.1.2
    have hu₀_ne : ∀ w ∈ W_dom, sqU (YW w - Qfn (u'W w)) ≠ 0 :=
      fun w hw => (hsqU _ hw.1.2).2
    have hγd : DifferentiableOn ℂ (fun w => sqγ (Qfn (u'W w))) W_dom :=
      hsqγ_diff.comp hQW_diff.differentiableOn fun _ hw => hw.1.1
    have hγ_ne : ∀ w ∈ W_dom, sqγ (Qfn (u'W w)) * (1 + sqγ (Qfn (u'W w))) ≠ 0 :=
      fun w hw => mul_ne_zero (hsqγ _ hw.1.1).2 hw.2
    have huz : DifferentiableOn ℂ (fun w => ∑ j : Fin s, u'W w j * w ⟨j.1 + 2, by omega⟩) W_dom :=
      DifferentiableOn.fun_sum fun j _ => (hu' j).mul (hz' j)
    have hvr : ∀ j : Fin s, DifferentiableOn ℂ (fun w =>
        sqU (YW w - Qfn (u'W w)) * (w ⟨j.1 + 2, by omega⟩ -
          (∑ l : Fin s, u'W w l * w ⟨l.1 + 2, by omega⟩) /
            (sqγ (Qfn (u'W w)) * (1 + sqγ (Qfn (u'W w)))) * u'W w j)) W_dom :=
      fun j => hu₀.mul ((hz' j).sub
        ((hdiv_diff huz (hγd.mul ((differentiableOn_const 1).add hγd)) hγ_ne).mul (hu' j)))
    have hc' : ∀ j : Fin s, DifferentiableOn ℂ (fun w =>
        (sqU (YW w - Qfn (u'W w)) * (w ⟨j.1 + 2, by omega⟩ -
          (∑ l : Fin s, u'W w l * w ⟨l.1 + 2, by omega⟩) /
            (sqγ (Qfn (u'W w)) * (1 + sqγ (Qfn (u'W w)))) * u'W w j) +
          (w ⟨d, by omega⟩ + c₀₀) * u'W w j) / sqU (YW w - Qfn (u'W w))) W_dom :=
      fun j => hdiv_diff ((hvr j).add (hc₀.mul (hu' j))) hu₀ hu₀_ne
    have hσd := ((hXt.sub (hc₀.pow 2)).sub
        (DifferentiableOn.fun_sum fun (j : Fin s) (_ : j ∈ Finset.univ) => (hc' j).pow 2)).add
      (hdiv_diff (DifferentiableOn.fun_sum fun (j : Fin s) (_ : j ∈ Finset.univ) => (hvr j).pow 2)
        (hu₀.pow 2) fun w hw => pow_ne_zero 2 (hu₀_ne w hw))
    refine differentiableOn_pi.mpr fun l => ?_
    by_cases hl1 : l.1 < d - 1
    · by_cases him : (⟨l.1, hl1⟩ : Fin r) = m
      · simp only [β, hl1, him, ↓reduceDIte]; exact hc₀
      · simp only [β, hl1, him, ↓reduceDIte]; exact hc' _
    · by_cases hl2 : l.1 < 2 * d - 2
      · by_cases him : (⟨l.1 - (d - 1), by omega⟩ : Fin r) = m
        · simp only [β, hl1, hl2, him, ↓reduceDIte]; exact hu₀
        · simp only [β, hl1, hl2, him, ↓reduceDIte]; exact hu' _
      · simp only [β, hl1, hl2, ↓reduceDIte]; exact hσd
  -- Helper identities: `(α q 0) - I*(α q 1) = Y`, `(α q 0) + I*(α q 1) = Xt`
  have hα_u'W : ∀ p : CSpace (2 * d - 1), u'W (α p) = u'Of p := fun p => by
    ext j
    have h0 : d + 1 + j.1 ≠ 0 := by omega
    have h1 : d + 1 + j.1 ≠ 1 := by omega
    have h2 : ¬ (d + 1 + j.1 < d) := by omega
    have h3 : d + 1 + j.1 ≠ d := by omega
    dsimp only [u'W, α, u'Of]
    rw [if_neg h0, if_neg h1, dif_neg h2, if_neg h3]
    have hj : (⟨d + 1 + j.1 - d - 1, by omega⟩ : Fin s) = j := Fin.ext (by dsimp only; omega)
    rw [hj, sub_add_cancel]
  have hI2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hα_Y : ∀ p : CSpace (2 * d - 1), YW (α p) = (uP p m) ^ 2 + Qfn (u'Of p) := fun p => by
    set Y : ℂ := (uP p m) ^ 2 + Qfn (u'Of p)
    set Xt : ℂ := σP p + (cP p m) ^ 2 + (∑ j : Fin s, (cP p (rest j).1) ^ 2) -
      (∑ j : Fin s, (cP p (rest j).1 * uP p m - cP p m * uP p (rest j).1) ^ 2) / (uP p m) ^ 2
    change (Xt + Y) / 2 - Complex.I * ((Xt - Y) / (2 * Complex.I)) = Y
    field_simp [hI2]; ring
  have hα_Xt : ∀ p : CSpace (2 * d - 1),
      α p ⟨0, by omega⟩ + Complex.I * α p ⟨1, by omega⟩ =
      σP p + (cP p m) ^ 2 + (∑ j : Fin s, (cP p (rest j).1) ^ 2) -
        (∑ j : Fin s, (cP p (rest j).1 * uP p m - cP p m * uP p (rest j).1) ^ 2) /
          (uP p m) ^ 2 := fun p => by
    set Y : ℂ := (uP p m) ^ 2 + Qfn (u'Of p)
    set Xt : ℂ := σP p + (cP p m) ^ 2 + (∑ j : Fin s, (cP p (rest j).1) ^ 2) -
      (∑ j : Fin s, (cP p (rest j).1 * uP p m - cP p m * uP p (rest j).1) ^ 2) / (uP p m) ^ 2
    change (Xt + Y) / 2 + Complex.I * ((Xt - Y) / (2 * Complex.I)) = Xt
    field_simp [hI2]; ring
  have hα_maps : MapsTo α Ω₁ W_dom := fun p hp => by
    have h1 : Qfn (u'W (α p)) ∈ ball q₀ rγ := by rw [hα_u'W p]; exact hp.1.1.1.2
    have h2 : YW (α p) - Qfn (u'W (α p)) ∈ ball (u₀₀ ^ 2) ru := by
      rw [hα_Y p, hα_u'W p, add_sub_cancel_right]; exact hp.1.1.2
    have h3 : 1 + sqγ (Qfn (u'W (α p))) ≠ 0 := by rw [hα_u'W p]; exact hp.1.2
    exact ⟨⟨h1, h2⟩, h3⟩
  have hleft : ∀ p ∈ Ω₁, β (α p) = p := fun p hp => by
    set c₀ := cP p m; set u₀ := uP p m
    set c' : Fin s → ℂ := fun j => cP p (rest j).1
    set u' : Fin s → ℂ := u'Of p
    set γ := sqγ (Qfn u')
    have hu'eq : (fun j : Fin s => α p ⟨d + 1 + j.1, by omega⟩ + u'₀ j) = u' := hα_u'W p
    have hc₀eq : α p ⟨d, by omega⟩ + c₀₀ = c₀ := by
      dsimp only [α]
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_pos rfl, sub_add_cancel]
    set v : Fin s → ℂ := fun j => c' j * u₀ - c₀ * u' j
    set Xt : ℂ := σP p + c₀ ^ 2 + (∑ j : Fin s, (c' j) ^ 2) - (∑ j : Fin s, (v j) ^ 2) / u₀ ^ 2
    have hXteq : α p ⟨0, by omega⟩ + Complex.I * α p ⟨1, by omega⟩ = Xt := hα_Xt p
    have hu₀eq : sqU ((α p ⟨0, by omega⟩ - Complex.I * α p ⟨1, by omega⟩) -
        Qfn (fun j : Fin s => α p ⟨d + 1 + j.1, by omega⟩ + u'₀ j)) = u₀ := by
      change sqU (YW (α p) - Qfn (u'W (α p))) = u₀
      rw [hα_Y p, hα_u'W p, add_sub_cancel_right]
      exact hsqU_eq p hp
    let z' : Fin s → ℂ :=
      fun j => (v j + (∑ k : Fin s, u' k * v k) / (1 + γ) * u' j) / u₀
    have hz'eq : (fun j : Fin s => α p ⟨j.1 + 2, by omega⟩) = z' := by
      ext j
      have h2 : j.1 + 2 < d := by have : j.1 < d - 2 := j.2; omega
      dsimp only [α]
      rw [if_neg (by omega), if_neg (by omega), dif_pos h2]
      exact congrArg z' (Fin.ext (Nat.add_sub_cancel j.1 2))
    obtain ⟨hγsq, hγ0⟩ := hsqγ (Qfn u') hp.1.1.1.2
    have hc'eq := rank1_left_inv c₀ u₀ u' γ hp.2.1 hγsq hγ0 hp.1.2 c'
    let uz := ∑ j : Fin s, u' j * z' j
    let v_rec : Fin s → ℂ := fun j => u₀ * (z' j - uz / (γ * (1 + γ)) * u' j)
    have hvrec_eq : v_rec = v := by
      ext j
      have hcj : (v_rec j + c₀ * u' j) / u₀ = c' j := congrFun hc'eq j
      have hh : v_rec j + c₀ * u' j = c' j * u₀ := (div_eq_iff hp.2.1).mp hcj
      change v_rec j = c' j * u₀ - c₀ * u' j
      linear_combination hh
    -- Package `β`'s local definitions cleanly via rewriting `(z', c₀, u', u₀, Xt)`!
    have hβ_c' : ∀ j : Fin s,
        (u₀ * (z' j - (∑ k : Fin s, u' k * z' k) / (γ * (1 + γ)) * u' j) + c₀ * u' j) / u₀ =
          c' j := fun j => congrFun hc'eq j
    ext l
    by_cases hl1 : l.1 < d - 1
    · by_cases him : (⟨l.1, hl1⟩ : Fin r) = m
      · dsimp only [β]; rw [dif_pos hl1, dif_pos him, hc₀eq]
        change p ⟨m.1, by omega⟩ = p l
        exact congrArg p (Fin.ext (by have h := congrArg Fin.val him; dsimp only at h ⊢; exact h.symm))
      · dsimp only [β]; rw [dif_pos hl1, dif_neg him]
        set j₀ : Fin s := rest.symm ⟨⟨l.1, hl1⟩, him⟩
        have hsub : (sqU ((α p ⟨0, by omega⟩ - Complex.I * α p ⟨1, by omega⟩) -
            Qfn (fun j => α p ⟨d + 1 + j.1, by omega⟩ + u'₀ j)) *
            (α p ⟨j₀.1 + 2, by omega⟩ -
              (∑ j : Fin s, (α p ⟨d + 1 + j.1, by omega⟩ + u'₀ j) * α p ⟨j.1 + 2, by omega⟩) /
              (sqγ (Qfn (fun j => α p ⟨d + 1 + j.1, by omega⟩ + u'₀ j)) *
                (1 + sqγ (Qfn (fun j => α p ⟨d + 1 + j.1, by omega⟩ + u'₀ j)))) *
              (α p ⟨d + 1 + j₀.1, by omega⟩ + u'₀ j₀)) +
            (α p ⟨d, by omega⟩ + c₀₀) * (α p ⟨d + 1 + j₀.1, by omega⟩ + u'₀ j₀)) /
            sqU ((α p ⟨0, by omega⟩ - Complex.I * α p ⟨1, by omega⟩) -
              Qfn (fun j => α p ⟨d + 1 + j.1, by omega⟩ + u'₀ j)) = c' j₀ := by
          rw [hu₀eq, hc₀eq]
          simp_rw [congrFun hu'eq, congrFun hz'eq]
          rw [show Qfn (fun j => u' j) = Qfn u' from rfl]
          exact hβ_c' j₀
        rw [hsub]
        have hrj : rest j₀ = ⟨⟨l.1, hl1⟩, him⟩ := rest.apply_symm_apply _
        change p ⟨(rest j₀).1.1, by omega⟩ = p l
        exact congrArg p (Fin.ext (by have h := congrArg (fun x => x.1.1) hrj; exact h))
    · by_cases hl2 : l.1 < 2 * d - 2
      · by_cases him : (⟨l.1 - (d - 1), by omega⟩ : Fin r) = m
        · dsimp only [β]; rw [dif_neg hl1, dif_pos hl2, dif_pos him, hu₀eq]
          change p ⟨d - 1 + m.1, by omega⟩ = p l
          have hm1 : l.1 - (d - 1) = m.1 := congrArg Fin.val him
          exact congrArg p (Fin.ext (by dsimp only; omega))
        · dsimp only [β]; rw [dif_neg hl1, dif_pos hl2, dif_neg him]
          set j₀ : Fin s := rest.symm ⟨⟨l.1 - (d - 1), by omega⟩, him⟩
          rw [congrFun hu'eq j₀]
          have hrj : (rest j₀).1.1 = l.1 - (d - 1) :=
            congrArg (fun x => x.1.1) (rest.apply_symm_apply ⟨⟨l.1 - (d - 1), by omega⟩, him⟩)
          change p ⟨d - 1 + (rest j₀).1.1, by omega⟩ = p l
          exact congrArg p (Fin.ext (by dsimp only; omega))
      · dsimp only [β]; rw [dif_neg hl1, dif_neg hl2, hXteq, hc₀eq, hu₀eq]
        simp_rw [congrFun hu'eq, congrFun hz'eq]
        have h1s : (∑ j : Fin s, ((v_rec j + c₀ * u' j) / u₀) ^ 2) = ∑ j : Fin s, (c' j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [hβ_c' j]
        have h2s : (∑ j : Fin s, (v_rec j) ^ 2) = ∑ j : Fin s, (v j) ^ 2 := by rw [hvrec_eq]
        change Xt - c₀ ^ 2 - (∑ j : Fin s, ((v_rec j + c₀ * u' j) / u₀) ^ 2) +
          (∑ j : Fin s, (v_rec j) ^ 2) / u₀ ^ 2 = p l
        rw [h1s, h2s]
        have hpl : p ⟨2 * d - 2, by omega⟩ = p l :=
          congrArg p (Fin.ext (by have := l.2; dsimp only; omega))
        dsimp only [Xt, σP]; rw [hpl]; ring
  have hright : ∀ w ∈ W_dom, β w ∈ Ω₁ → α (β w) = w := fun w hw _ => by
    set z₀ := w ⟨0, by omega⟩; set z₁ := w ⟨1, by omega⟩
    set z' : Fin s → ℂ := fun j => w ⟨j.1 + 2, by omega⟩
    set c₀ := w ⟨d, by omega⟩ + c₀₀
    set u' : Fin s → ℂ := u'W w
    set Y := z₀ - Complex.I * z₁
    set Xt := z₀ + Complex.I * z₁
    set u₀ := sqU (Y - Qfn u')
    set γ := sqγ (Qfn u')
    set uz := ∑ j : Fin s, u' j * z' j
    set v_rec : Fin s → ℂ := fun j => u₀ * (z' j - uz / (γ * (1 + γ)) * u' j)
    set c' : Fin s → ℂ := fun j => (v_rec j + c₀ * u' j) / u₀
    set σ := Xt - c₀ ^ 2 - (∑ j, (c' j) ^ 2) + (∑ j, (v_rec j) ^ 2) / u₀ ^ 2
    have hcm : cP (β w) m = c₀ := by
      have hm1 : m.1 < d - 1 := m.2
      dsimp only [cP, β]; rw [dif_pos hm1, dif_pos rfl]
    have hum' : uP (β w) m = u₀ := by
      have hm0 : m.1 < d - 1 := m.2
      have h1 : ¬ (d - 1 + m.1 < d - 1) := by omega
      have h2 : d - 1 + m.1 < 2 * d - 2 := by omega
      have hm' : (⟨d - 1 + m.1 - (d - 1), by omega⟩ : Fin r) = m :=
        Fin.ext (Nat.add_sub_cancel_left (d - 1) m.1)
      dsimp only [uP, β]; rw [dif_neg h1, dif_pos h2, dif_pos hm']
    have hc'm : ∀ j : Fin s, cP (β w) (rest j).1 = c' j := fun j => by
      have hj1 : (rest j).1.1 < d - 1 := (rest j).1.2
      have hjne : (⟨(rest j).1.1, hj1⟩ : Fin r) ≠ m := (rest j).2
      dsimp only [cP, β]; rw [dif_pos hj1, dif_neg hjne]
      exact congrArg c' (rest.symm_apply_apply j)
    have hu'm : ∀ j : Fin s, uP (β w) (rest j).1 = u' j := fun j => by
      have hj0 : (rest j).1.1 < d - 1 := (rest j).1.2
      have h1 : ¬ (d - 1 + (rest j).1.1 < d - 1) := by omega
      have h2 : d - 1 + (rest j).1.1 < 2 * d - 2 := by omega
      have hj' : (⟨d - 1 + (rest j).1.1 - (d - 1), by omega⟩ : Fin r) = (rest j).1 :=
        Fin.ext (Nat.add_sub_cancel_left (d - 1) (rest j).1.1)
      have hjne : (⟨d - 1 + (rest j).1.1 - (d - 1), by omega⟩ : Fin r) ≠ m :=
        hj'.symm ▸ (rest j).2
      dsimp only [uP, β]; rw [dif_neg h1, dif_pos h2, dif_neg hjne]
      have hsub : (⟨⟨d - 1 + (rest j).1.1 - (d - 1), by omega⟩, hjne⟩ : {i : Fin r // i ≠ m}) =
          rest j := Subtype.ext hj'
      rw [hsub, rest.symm_apply_apply]
    have hσm : σP (β w) = σ := by
      have h1 : ¬ (2 * d - 2 < d - 1) := by omega
      have h2 : ¬ (2 * d - 2 < 2 * d - 2) := by omega
      dsimp only [σP, β]; rw [dif_neg h1, dif_neg h2]
    obtain ⟨hu₀sq, hu₀0⟩ := hsqU (Y - Qfn u') hw.1.2
    obtain ⟨hγsq, hγ0⟩ := hsqγ (Qfn u') hw.1.1
    have hv_eq : ∀ j : Fin s, c' j * u₀ - c₀ * u' j = v_rec j := fun j => by
      exact (congrArg (· - c₀ * u' j) (div_mul_cancel₀ (v_rec j + c₀ * u' j) hu₀0)).trans (add_sub_cancel_right _ _)
    have hY_eq : u₀ ^ 2 + Qfn u' = Y := by rw [hu₀sq]; ring
    have hXt_eq : σ + c₀ ^ 2 + (∑ j, (c' j) ^ 2) - (∑ j, (v_rec j) ^ 2) / u₀ ^ 2 = Xt := by
      dsimp only [σ]; ring
    have hz'_eq := rank1_right_inv c₀ u₀ u' γ hu₀0 hγsq hγ0 hw.2 z'
    have hQ_eq : Qfn (fun j => uP (β w) (rest j).1) = Qfn u' := by simp_rw [hu'm]
    have hXt_β : σP (β w) + (cP (β w) m) ^ 2 + (∑ j : Fin s, (cP (β w) (rest j).1) ^ 2) -
        (∑ j : Fin s, (cP (β w) (rest j).1 * uP (β w) m - cP (β w) m * uP (β w) (rest j).1) ^ 2) /
          (uP (β w) m) ^ 2 = Xt := by
      rw [hσm, hcm, hum']; simp_rw [hc'm, hu'm, hv_eq]; exact hXt_eq
    have hY_β : (uP (β w) m) ^ 2 + Qfn (fun j => uP (β w) (rest j).1) = Y := by
      rw [hum', hQ_eq]; exact hY_eq
    ext l
    by_cases h0 : l.1 = 0
    · dsimp only [α]; rw [if_pos h0, hXt_β, hY_β]
      have hl : w ⟨0, by omega⟩ = w l := congrArg w (Fin.ext h0.symm)
      dsimp only [Xt, Y, z₀]; rw [← hl]; ring
    · by_cases h1 : l.1 = 1
      · dsimp only [α]; rw [if_neg h0, if_pos h1, hXt_β, hY_β]
        have hl : w ⟨1, by omega⟩ = w l := congrArg w (Fin.ext h1.symm)
        dsimp only [Xt, Y, z₁]; rw [← hl]; field_simp [hI2]; ring
      · by_cases hld : l.1 < d
        · dsimp only [α]; rw [if_neg h0, if_neg h1, dif_pos hld, hcm, hum', hQ_eq]
          simp_rw [hc'm, hu'm]
          set j₀ : Fin s := ⟨l.1 - 2, by omega⟩
          have hjz : ((c' j₀ * u₀ - c₀ * u' j₀) +
              (∑ j : Fin s, u' j * (c' j * u₀ - c₀ * u' j)) / (1 + γ) * u' j₀) / u₀ = z' j₀ :=
            congrFun hz'_eq j₀
          rw [hjz]
          exact congrArg w (Fin.ext (by dsimp only [j₀]; omega))
        · by_cases hld2 : l.1 = d
          · dsimp only [α]; rw [if_neg h0, if_neg h1, dif_neg hld, if_pos hld2, hcm]
            dsimp only [c₀]; rw [add_sub_cancel_right]
            exact congrArg w (Fin.ext hld2.symm)
          · dsimp only [α]; rw [if_neg h0, if_neg h1, dif_neg hld, if_neg hld2, hu'm]
            dsimp only [u', u'W]; rw [add_sub_cancel_right]
            exact congrArg w (Fin.ext (by have := l.2; dsimp only; omega))
  let Ω₂ : Set (CSpace (2 * d - 1)) := W_dom ∩ β ⁻¹' Ω₁
  have hΩ₂ : IsOpen Ω₂ := hβ_diff.continuousOn.isOpen_inter_preimage hW_dom hΩ₁
  have hbij : BijOn α Ω₁ Ω₂ :=
    ⟨fun p hp => ⟨hα_maps hp, by change β (α p) ∈ Ω₁; rwa [hleft p hp]⟩,
      fun a ha b hb h => by rw [← hleft a ha, ← hleft b hb, h],
      fun w hw => ⟨β w, hw.2, hright w hw.1 hw.2⟩⟩
  have hαp₀ : α p₀ = 0 := by
    set L : ℂ := ∑ j : Fin r, cP p₀ j * uP p₀ j
    have hv0 : ∀ j : Fin s, cP p₀ (rest j).1 * u₀₀ - c₀₀ * u'₀ j = 0 := fun j => by
      simp only [u₀₀, c₀₀, u'₀, hci (rest j).1, hci m]; ring
    have hY0 : u₀₀ ^ 2 + Qfn u'₀ = 0 := by rw [show Qfn u'₀ = q₀ from rfl, hq₀_eq]; ring
    have hXt0 : σP p₀ + c₀₀ ^ 2 + (∑ j : Fin s, (cP p₀ (rest j).1) ^ 2) -
        (∑ j : Fin s, (cP p₀ (rest j).1 * u₀₀ - c₀₀ * u'₀ j) ^ 2) / u₀₀ ^ 2 = 0 := by
      simp only [hv0, zero_pow two_ne_zero, Finset.sum_const_zero, zero_div, sub_zero, hσL]
      have hcsum : c₀₀ ^ 2 + (∑ j : Fin s, (cP p₀ (rest j).1) ^ 2) =
          ∑ i : Fin r, (cP p₀ i) ^ 2 := (hsplit fun i => (cP p₀ i) ^ 2).symm
      rw [add_assoc, hcsum]
      have : (∑ i : Fin r, (cP p₀ i) ^ 2) = L ^ 2 * ∑ i : Fin r, (uP p₀ i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hci i]; ring
      rw [this, show (∑ i : Fin r, (uP p₀ i) ^ 2) = -1 from by linear_combination hdσ]; ring
    ext l
    by_cases h0 : l.1 = 0
    · dsimp only [α]; rw [if_pos h0]; simp [u₀₀, c₀₀, u'₀, hY0, hXt0]
    · by_cases h1 : l.1 = 1
      · dsimp only [α]; rw [if_neg h0, if_pos h1]; simp [u₀₀, c₀₀, u'₀, hY0, hXt0]
      · by_cases hld : l.1 < d
        · dsimp only [α]; rw [if_neg h0, if_neg h1, dif_pos hld]; simp [u₀₀, c₀₀, u'₀, hv0]
        · by_cases hld2 : l.1 = d
          · dsimp only [α]; rw [if_neg h0, if_neg h1, dif_neg hld, if_pos hld2]; simp [c₀₀]
          · dsimp only [α]; rw [if_neg h0, if_neg h1, dif_neg hld, if_neg hld2]; simp [u'₀]
  have hsum_nf : ∀ q ∈ Ω₁, F q =
      ∑ i : Fin (2 * d - 1), if i.1 < d then (α q i) ^ 2 else 0 := fun q hq => by
    obtain ⟨hγsq, _⟩ := hsqγ (Qfn (u'Of q)) hq.1.1.1.2
    have hid := phiModel_sum_sq (cP q m) (uP q m) (fun j => cP q (rest j).1) (u'Of q)
      (σP q) (sqγ (Qfn (u'Of q))) hq.2.1 hγsq hq.1.2
    have hF_split : F q = (cP q m * uP q m + ∑ j : Fin s, cP q (rest j).1 * u'Of q j) ^ 2 +
        ((cP q m) ^ 2 + ∑ j : Fin s, (cP q (rest j).1) ^ 2) +
        σP q * (1 + (uP q m) ^ 2 + ∑ j : Fin s, (u'Of q j) ^ 2) := by
      change phiModel r (cP q) (uP q) (σP q) = _
      dsimp only [phiModel]
      rw [hsplit (fun i => cP q i * uP q i), hsplit (fun i => (cP q i) ^ 2),
        hsplit (fun i => (uP q i) ^ 2), ← add_assoc (1 : ℂ)]
    rw [hF_split, ← hid]
    -- Split the Fin (2*d-1) sum into i=0, i=1, and 2 ≤ i < d (indexed by Fin s)
    let i0 : Fin (2 * d - 1) := ⟨0, by omega⟩
    let i1 : Fin (2 * d - 1) := ⟨1, by omega⟩
    have h01 : i1 ≠ i0 := fun e => one_ne_zero (congrArg Fin.val e)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ i1⟩)]
    have ha0 : (if i0.1 < d then (α q i0) ^ 2 else 0) = (α q i0) ^ 2 :=
      if_pos (by dsimp only [i0]; omega)
    have ha1 : (if i1.1 < d then (α q i1) ^ 2 else 0) = (α q i1) ^ 2 :=
      if_pos (by dsimp only [i1]; omega)
    have hrest_sum : (∑ i ∈ (Finset.univ.erase i0).erase i1,
        if i.1 < d then (α q i) ^ 2 else 0) =
        ∑ j : Fin s, (α q ⟨j.1 + 2, by omega⟩) ^ 2 := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun j _ => ⟨j.1 + 2, by omega⟩)
        (fun j _ => Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun e => by have h := congrArg Fin.val e; dsimp only [i1] at h; omega,
            Finset.mem_erase.mpr ⟨fun e => by have h := congrArg Fin.val e; dsimp only [i0] at h; omega,
              Finset.mem_univ _⟩⟩, by have : j.1 < d - 2 := j.2; dsimp only; omega⟩)
        (fun a _ b _ e => Fin.ext (by have h := congrArg Fin.val e; dsimp only at h; omega))
        (fun i hi => by
          obtain ⟨hi1, hid'⟩ := Finset.mem_filter.mp hi
          have hne1 : i.1 ≠ 1 := fun e => (Finset.mem_erase.mp hi1).1 (Fin.ext e)
          have hne0 : i.1 ≠ 0 := fun e => (Finset.mem_erase.mp (Finset.mem_erase.mp hi1).2).1
            (Fin.ext e)
          exact ⟨⟨i.1 - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
        (fun _ _ => rfl)
    rw [ha0, ha1, hrest_sum, ← add_assoc ((α q i0) ^ 2)]
    symm
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun j _ => ?_)
    · dsimp only [α, i0, Qfn, u'Of]; rw [if_pos rfl]
      exact congrArg (· ^ 2) (by ring)
    · dsimp only [α, i1, Qfn, u'Of]; rw [if_neg one_ne_zero, if_pos rfl]
      exact congrArg (· ^ 2) (by ring)
    · have h2 : j.1 + 2 < d := by have : j.1 < d - 2 := j.2; omega
      dsimp only [α, u'Of]; rw [if_neg (by omega), if_neg (by omega), dif_pos h2]
      have hj : (⟨j.1 + 2 - 2, by omega⟩ : Fin s) = j := Fin.ext (Nat.add_sub_cancel j.1 2)
      rw [hj]
  exact ⟨Ω₁, Ω₂, α, β, hΩ₁, hΩ₂, hp₀_Ω₁, fun _ hp => hp.1.1.1.1, hαp₀, hbij,
    fun _ hw => hw.2, hleft, fun w hw => hright w hw.1 hw.2,
    hα_diff, hβ_diff.mono inter_subset_left, hsum_nf⟩

/-- Type IV chart: local Hilbert chart near the Lefschetz critical point `p₀` (where
`π x = ∑ i, (C.φ x i)²`) for any index `k : Fin d`. -/
noncomputable def lefHilbGoodChart {d : ℕ} (hd : 3 ≤ d) {E : Type} [TopologicalSpace E]
    [ChartedSpace (CSpace d) E] {π : E → ℂ} (hπ : MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π)
    (Z_def : Hilb2Rel d E π) (C : ChartData d E)
    (hlef : ∀ x ∈ C.U, π x = ∑ i : Fin d, (C.φ x i) ^ 2)
    (k : Fin d) : GoodChart d E π := by
  classical
  have hcard : Fintype.card {j : Fin d // j ≠ k} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let idx : {j : Fin d // j ≠ k} ≃ Fin (d - 1) := Fintype.equivFinOfCardEq hcard
  have hsplit : ∀ f : Fin d → ℂ, (∑ i : Fin d, f i) =
      f k + ∑ l : Fin (d - 1), f (idx.symm l).1 := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; congr 1; symm
    exact Finset.sum_bij (fun l _ => (idx.symm l).1)
      (fun l _ => Finset.mem_erase.mpr ⟨(idx.symm l).2, Finset.mem_univ _⟩)
      (fun a _ b _ h => idx.symm.injective (Subtype.ext h))
      (fun j hj => ⟨idx ⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  let c'P : CSpace (2 * d - 1) → Fin (d - 1) → ℂ := fun p l => p ⟨l.1, by omega⟩
  let u'P : CSpace (2 * d - 1) → Fin (d - 1) → ℂ := fun p l => p ⟨d - 1 + l.1, by omega⟩
  let σOf : CSpace (2 * d - 1) → ℂ := fun p => p ⟨2 * d - 2, by omega⟩
  let cOf : CSpace (2 * d - 1) → CSpace d := fun p j =>
    if hj : j = k then -∑ l : Fin (d - 1), c'P p l * u'P p l
    else c'P p (idx ⟨j, hj⟩)
  let uOf : CSpace (2 * d - 1) → CSpace d := fun p j =>
    if hj : j = k then 1 else u'P p (idx ⟨j, hj⟩)
  let recP : CSpace d → CSpace d → ℂ → CSpace (2 * d - 1) := fun c u σ l =>
    if hl1 : l.1 < d - 1 then c (idx.symm ⟨l.1, hl1⟩).1
    else if hl2 : l.1 < 2 * d - 2 then u (idx.symm ⟨l.1 - (d - 1), by omega⟩).1
    else σ
  have hπψ : ∀ z ∈ C.V, π (C.ψ z) = ∑ i : Fin d, (z i) ^ 2 := fun z hz => by
    rw [hlef _ (C.maps_ψ hz), C.right_inv z hz]
  have horth : ∀ p, (∑ i : Fin d, cOf p i * uOf p i) = 0 := fun p => by
    rw [hsplit (fun i => cOf p i * uOf p i)]
    simp only [cOf, uOf, ↓reduceDIte, (idx.symm _).2, idx.apply_symm_apply, mul_one,
      neg_add_cancel]
  have hquad : ∀ p (w : ℂ), (∑ i : Fin d, (cOf p i + w * uOf p i) ^ 2) =
      phiModel (d - 1) (c'P p) (u'P p) (w ^ 2) := fun p w => by
    have hexp : (∑ i : Fin d, (cOf p i + w * uOf p i) ^ 2) =
        (∑ i, (cOf p i) ^ 2) + 2 * w * (∑ i, cOf p i * uOf p i) +
          w ^ 2 * (∑ i, (uOf p i) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, horth p, mul_zero, add_zero, hsplit (fun i => (cOf p i) ^ 2),
      hsplit (fun i => (uOf p i) ^ 2)]
    simp only [cOf, uOf, ↓reduceDIte, (idx.symm _).2, idx.apply_symm_apply, phiModel,
      neg_sq, one_pow]
  have hπ_fd : ∀ z ∈ C.V, ∀ u : CSpace d,
      fderiv ℂ (π ∘ C.ψ) z u = 2 * ∑ i : Fin d, z i * u i := fun z hz u => by
    have hev : (π ∘ C.ψ) =ᶠ[𝓝 z] fun y : CSpace d => ∑ i : Fin d, (y i) ^ 2 :=
      eventually_of_mem (C.open_V.mem_nhds hz) hπψ
    have hfd : HasFDerivAt (fun y : CSpace d => ∑ i : Fin d, (y i) ^ 2)
        (∑ i : Fin d, (2 * z i) • ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin d => ℂ) i) z :=
      HasFDerivAt.fun_sum fun i _ => by
        simpa [pow_one] using ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin d => ℂ) i).hasFDerivAt (x := z)).pow 2
    rw [(hfd.congr_of_eventuallyEq hev).fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  let projF : CSpace (2 * d - 1) → ℂ := fun p => phiModel (d - 1) (c'P p) (u'P p) (σOf p)
  have hprojF_diff : Differentiable ℂ projF := by
    unfold projF phiModel
    exact (((Differentiable.fun_sum fun _ _ =>
        (differentiable_apply _).mul (differentiable_apply _)).pow 2).add
      (Differentiable.fun_sum fun _ _ => (differentiable_apply _).pow 2)).add
      ((differentiable_apply _).mul
        ((Differentiable.fun_sum fun _ _ => (differentiable_apply _).pow 2).const_add 1))
  refine buildLocalHilbGoodChart hπ Z_def C k cOf uOf σOf recP
    (differentiable_pi.mpr fun j => by
      by_cases hj : j = k
      · simp only [cOf, hj, ↓reduceDIte]
        exact (Differentiable.fun_sum fun _ _ =>
          (differentiable_apply _).mul (differentiable_apply _)).neg
      · simp only [cOf, hj, ↓reduceDIte]; exact differentiable_apply _)
    (differentiable_pi.mpr fun j => by
      by_cases hj : j = k
      · simp [uOf, hj]
      · simp only [uOf, hj, ↓reduceDIte]; exact differentiable_apply _)
    (differentiable_apply _)
    (fun _ => by simp [uOf])
    (fun p => by
      ext l
      by_cases hl1 : l.1 < d - 1
      · set sub := idx.symm ⟨l.1, hl1⟩
        simp only [recP, hl1, ↓reduceDIte]
        dsimp only [cOf]; rw [dif_neg sub.2]
        simp only [idx.apply_symm_apply, c'P]
      · by_cases hl2 : l.1 < 2 * d - 2
        · set sub := idx.symm ⟨l.1 - (d - 1), by omega⟩
          simp only [recP, hl1, hl2, ↓reduceDIte]
          dsimp only [uOf]; rw [dif_neg sub.2]
          simp only [idx.apply_symm_apply, u'P]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · simp only [recP, hl1, hl2, ↓reduceDIte, σOf]
          have hl_lt := l.2; congr 1; exact Fin.ext (by dsimp only; omega))
    (fun {m S c u σ} hc hu hσ => differentiableOn_pi.mpr fun l => by
      by_cases hl1 : l.1 < d - 1
      · simp only [recP, hl1, ↓reduceDIte]
        exact (differentiable_apply _).comp_differentiableOn hc
      · by_cases hl2 : l.1 < 2 * d - 2
        · simp only [recP, hl1, hl2, ↓reduceDIte]
          exact (differentiable_apply _).comp_differentiableOn hu
        · simp only [recP, hl1, hl2, ↓reduceDIte]; exact hσ)
    (fun p hp w hw _ => by
      have hm : cOf p - w • uOf p ∈ C.V := by
        simpa [sub_eq_add_neg, neg_smul] using hp (-w) (by rw [neg_sq, hw])
      rw [hπψ _ (hp w hw), hπψ _ hm]
      have h1 := hquad p w; have h2 := hquad p (-w)
      rw [neg_sq] at h2
      have hsub : (∑ i : Fin d, (cOf p i - w * uOf p i) ^ 2) = ∑ i : Fin d, (cOf p i + -w * uOf p i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1, hsub, h2])
    (fun p hp hσ => by
      have hcV : cOf p ∈ C.V := by simpa using hp 0 (by simp [hσ])
      rw [hπ_fd _ hcV, horth p, mul_zero])
    (fun c u σ huk hin hf2 hf0 => by
      have hcu0 : (∑ i : Fin d, c i * u i) = 0 := by
        by_cases hσ : σ = 0
        · have hcV : c ∈ C.V := by simpa using hin 0 (by simp [hσ])
          have h0 := hf0 hσ; rw [hπ_fd _ hcV] at h0
          exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
        · set w : ℂ := σ ^ ((1 : ℂ) / 2)
          have hw : w ^ 2 = σ := by
            simp only [w, ← Complex.cpow_nat_mul]
            rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
          have hw0 : w ≠ 0 := fun h0 => hσ (by rw [← hw, h0, zero_pow two_ne_zero])
          have hm : c - w • u ∈ C.V := by
            simpa [sub_eq_add_neg, neg_smul] using hin (-w) (by rw [neg_sq, hw])
          have he := hf2 w hw hw0; rw [hπψ _ (hin w hw), hπψ _ hm] at he
          have hdiff : (∑ i : Fin d, (c i + w * u i) ^ 2) - (∑ i : Fin d, (c i - w * u i) ^ 2) =
              (4 * w) * ∑ i : Fin d, c i * u i := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          have h0 : (4 * w) * ∑ i : Fin d, c i * u i = 0 := by
            rw [← hdiff]; exact sub_eq_zero.mpr he
          exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hw0)
      have hc'eq : ∀ l : Fin (d - 1), c'P (recP c u σ) l = c (idx.symm l).1 := fun l => by
        simp [c'P, recP, l.2]
      have hu'eq : ∀ l : Fin (d - 1), u'P (recP c u σ) l = u (idx.symm l).1 := fun l => by
        have h1 : ¬ (d - 1 + l.1 < d - 1) := by omega
        have h2 : d - 1 + l.1 < 2 * d - 2 := by omega
        simp only [u'P, recP, h1, h2, ↓reduceDIte]
        rw [show (⟨d - 1 + l.1 - (d - 1), by omega⟩ : Fin (d - 1)) = l from Fin.ext (Nat.add_sub_cancel_left (d - 1) l.1)]
      refine ⟨?_, ?_, ?_⟩
      · ext j; by_cases hj : j = k
        · subst hj
          simp only [cOf, ↓reduceDIte, hc'eq, hu'eq]
          rw [hsplit (fun i => c i * u i), huk, mul_one] at hcu0
          linear_combination -hcu0
        · simp [cOf, hj, hc'eq]
      · ext j; by_cases hj : j = k
        · subst hj; simp [uOf, huk]
        · simp [uOf, hj, hu'eq]
      · have h1 : ¬ (2 * d - 2 < d - 1) := by omega
        simp [σOf, recP, h1])
    projF hprojF_diff
    (fun p hp w hw => by
      rw [hπψ _ (hp w hw)]
      simpa [projF, hw] using hquad p w)
    (fun tgt htgt p hp hfp => phiModel_normal_form hd htgt hp hfp)

/-! ### 3.6 Assembling the atlas, manifold structure, Hausdorffness, and Morse-Bott theorem -/

theorem main_theorem (d : ℕ) (hd : 3 ≤ d) (E : Type) [TopologicalSpace E] [T2Space E]
    [ChartedSpace (CSpace d) E] [IsManifold (cModel d) ∞ E]
    (π : E → ℂ) (hLef : IsLefschetzFibration d π) :
    ∃ instTop : TopologicalSpace (Hilb2Rel d E π),
      let _ : TopologicalSpace (Hilb2Rel d E π) := instTop
      ∃ instChart : ChartedSpace (CSpace (2 * d - 1)) (Hilb2Rel d E π),
        let _ : ChartedSpace (CSpace (2 * d - 1)) (Hilb2Rel d E π) := instChart
        T2Space (Hilb2Rel d E π) ∧
        IsManifold (cModel (2 * d - 1)) ∞ (Hilb2Rel d E π) ∧
        (∀ (m : ℕ) (S : Set (CSpace m)), IsOpen S →
          ∀ γ : CSpace m → Hilb2Rel d E π,
            MDifferentiableOn (cModel m) (cModel (2 * d - 1)) γ S ↔
              IsHolomorphicFamily S γ) ∧
        IsMorseBottNodalDegeneration d (hilbProj (d := d) (E := E) (π := π)) := by
  classical
  obtain ⟨hπ, p₀, hp₀_val, hcrit_iff, U_L, V_L, φ_L, hp₀_U, hφ_L0, hbihol_L, hπ_L⟩ := hLef
  let C_L0 := ChartData.extract hbihol_L
  have h0_VL : (0 : CSpace d) ∈ C_L0.V := hφ_L0 ▸ C_L0.maps_φ hp₀_U
  obtain ⟨rL, hrL, hrL_sub⟩ := Metric.isOpen_iff.mp C_L0.open_V 0 h0_VL
  let C_L := C_L0.restrictOpen isOpen_ball hrL_sub
  have hp₀_CL : p₀ ∈ C_L.U := ⟨hp₀_U, by change φ_L p₀ ∈ ball 0 rL; rw [hφ_L0]; exact mem_ball_self hrL⟩
  have hlef_CL : ∀ x ∈ C_L.U, π x = ∑ i : Fin d, (C_L.φ x i) ^ 2 := fun x hx => hπ_L x hx.1
  -- Construct an explicit critical point `Z_crit : Hilb2Rel d E π` (also used as default fallback):
  -- punctual double point at `p₀` along the isotropic vector `v_iso = e₀ + I • e₁`!
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let v_iso : CSpace d := fun i => if i = i0 then 1 else if i = i1 then Complex.I else 0
  have hviso_ne : v_iso ≠ 0 := fun h => (one_ne_zero (α := ℂ)) (by simpa [v_iso] using congrFun h i0)
  have hπ_fd0 : fderiv ℂ (π ∘ C_L.ψ) (C_L.φ p₀) v_iso = 0 := by
    have hev : (π ∘ C_L.ψ) =ᶠ[𝓝 (0 : CSpace d)] fun z : CSpace d => ∑ i : Fin d, (z i) ^ 2 :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrL)) fun z hz => by
        change π (C_L.ψ z) = _; rw [hlef_CL _ (C_L.maps_ψ hz), C_L.right_inv z hz]
    have hfd : HasFDerivAt (fun z : CSpace d => ∑ i : Fin d, (z i) ^ 2)
        (0 : CSpace d →L[ℂ] ℂ) 0 :=
      (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
          i).hasFDerivAt (x := (0 : CSpace d))).pow 2).congr_fderiv (by ext v; simp)
    have hφ0 : C_L.φ p₀ = 0 := hφ_L0
    rw [hφ0, (hfd.congr_of_eventuallyEq hev).fderiv]; rfl
  let Z_def : Hilb2Rel d E π := mkDoublePt hπ C_L hp₀_CL hviso_ne hπ_fd0
  -- Build a fixed submersion chart `C_sub q U_amb` for each `q ≠ p₀` and open `U_amb ∋ q`:
  have hreg_of_ne : ∀ {q : E}, q ≠ p₀ → ¬ IsCriticalPoint d π q :=
    fun hne hc => hne ((hcrit_iff _).mp hc)
  -- Collection `𝒢 : Set (GoodChart d E π)` containing all Type IV charts (on `C_L`),
  -- all Type III charts (on submersion charts of `q ≠ p₀`), and all Type I/II charts!
  let 𝒢 : Set (GoodChart d E π) :=
    {G | (∃ k : Fin d, G = lefHilbGoodChart hd hπ Z_def C_L hlef_CL k) ∨
         (∃ (C : ChartData d E) (t₀ : ℂ) (hsubm : ∀ x ∈ C.U, π x = t₀ + C.φ x i0)
            (k : Fin d) (hk0 : k ≠ i0),
            G = submHilbGoodChart hd hπ Z_def C t₀ hsubm k hk0) ∨
         (∃ (C₁ C₂ : ChartData d E) (r₂ : ℝ) (t₀ : ℂ)
            (hdisj : Disjoint C₁.U C₂.U) (hV₂ : C₂.V = ball 0 r₂)
            (hsubm₂ : ∀ x ∈ C₂.U, π x = t₀ + C₂.φ x i0)
            (hπ_bnd : ∀ x ∈ C₁.U, ‖π x - t₀‖ < r₂)
            (hmode : (∀ x ∈ C₁.U, π x = t₀ + C₁.φ x i0) ∨
                     (t₀ = 0 ∧ ∀ x ∈ C₁.U, π x = ∑ i : Fin d, (C₁.φ x i) ^ 2)),
            G = twoPtGoodChart hd hπ Z_def C₁ C₂ r₂ t₀ hdisj hV₂ hsubm₂ hπ_bnd hmode)}
  -- Every `Z : Hilb2Rel d E π` is covered by some `G ∈ 𝒢`!
  have hcover : ∀ Z : Hilb2Rel d E π, ∃ G ∈ 𝒢, Z ∈ G.pe.source := fun Z => by
    rcases hilb2_trichotomy hπ Z with ⟨x₁, x₂, hne, hπeq, rfl⟩ | ⟨x₀, hsx, _, hall⟩
    · -- Ensure `x₂ ≠ p₀` (swapping if necessary since `x₁ ≠ x₂`)
      suffices haux : ∀ (a b : E) (hab : a ≠ b) (hpab : π a = π b), b ≠ p₀ →
          ∃ G ∈ 𝒢, mkTwoPt hπ a b hab hpab ∈ G.pe.source by
        by_cases hx₂ : x₂ ≠ p₀
        · exact haux x₁ x₂ hne hπeq hx₂
        · push Not at hx₂
          have hx₁ : x₁ ≠ p₀ := fun e => hne (e.trans hx₂.symm)
          rw [mkTwoPt_comm hπ hne hπeq]
          exact haux x₂ x₁ hne.symm hπeq.symm hx₁
      intro a b hab hpab hbp₀
      obtain ⟨Ua, Ub, hUa, hUb, haU, hbU, hdisjU⟩ := t2_separation hab
      obtain ⟨C₂, r₂, hr₂, hV₂, hC₂_sub, hbC₂, _, hsubm₂⟩ :=
        exists_submersion_chart (by omega) hπ (hreg_of_ne hbp₀) hUb hbU
      have hdisj_a : ∀ {W : Set E}, W ⊆ Ua → Disjoint W C₂.U :=
        fun hW => hdisjU.mono hW hC₂_sub
      by_cases hap₀ : a = p₀
      · subst hap₀
        have htb : π b = 0 := hpab.symm.trans hp₀_val
        have hsubm₂' : ∀ x ∈ C₂.U, π x = 0 + C₂.φ x i0 := fun x hx => htb ▸ hsubm₂ x hx
        let U₁_pre := C_L.U ∩ Ua ∩ π ⁻¹' ball 0 r₂
        have hU₁_pre : IsOpen U₁_pre :=
          (C_L.open_U.inter hUa).inter (isOpen_ball.preimage hπ.continuous)
        have ha_pre : a ∈ U₁_pre :=
          ⟨⟨hp₀_CL, haU⟩, by show π a ∈ ball 0 r₂; rw [mem_ball_zero_iff, hp₀_val, norm_zero]; exact hr₂⟩
        let C₁ := C_L.restrictOpen
          (C_L.hol_ψ.continuousOn.isOpen_inter_preimage C_L.open_V hU₁_pre) inter_subset_left
        have haC₁ : a ∈ C₁.U :=
          ⟨hp₀_CL, C_L.maps_φ hp₀_CL, by change C_L.ψ (C_L.φ a) ∈ U₁_pre; rwa [C_L.left_inv a hp₀_CL]⟩
        have hC₁_Ua : C₁.U ⊆ Ua := fun x hx => by
          have := hx.2.2.1.2; rwa [C_L.left_inv x hx.1] at this
        have hπ_bnd : ∀ x ∈ C₁.U, ‖π x - 0‖ < r₂ := fun x hx => by
          have := mem_ball_zero_iff.mp hx.2.2.2
          rwa [C_L.left_inv x hx.1, ← sub_zero (π x)] at this
        have hlef₁ : ∀ x ∈ C₁.U, π x = ∑ i : Fin d, (C₁.φ x i) ^ 2 :=
          fun x hx => hlef_CL x hx.1
        refine ⟨twoPtGoodChart hd hπ Z_def C₁ C₂ r₂ 0 (hdisj_a hC₁_Ua) hV₂ hsubm₂' hπ_bnd
          (Or.inr ⟨rfl, hlef₁⟩),
          Or.inr (Or.inr ⟨C₁, C₂, r₂, 0, _, hV₂, hsubm₂', hπ_bnd, _, rfl⟩),
          a, b, hab, hpab, haC₁, hbC₂, rfl⟩
      · obtain ⟨C₁_0, r₁, hr₁, hV₁, hC₁_sub, haC₁_0, hφ1a, hsubm₁⟩ :=
          exists_submersion_chart (by omega) hπ (hreg_of_ne hap₀) hUa haU
        set r₁' : ℝ := min r₁ r₂
        have hr₁' : 0 < r₁' := lt_min hr₁ hr₂
        let C₁ := C₁_0.restrictOpen (isOpen_ball : IsOpen (ball (0 : CSpace d) r₁'))
          (hV₁.symm ▸ ball_subset_ball (min_le_left _ _))
        have haC₁ : a ∈ C₁.U :=
          ⟨haC₁_0, by change C₁_0.φ a ∈ ball 0 r₁'; rw [hφ1a]; exact mem_ball_self hr₁'⟩
        have hC₁_Ua : C₁.U ⊆ Ua := fun _ hx => hC₁_sub hx.1
        have hsubm₁' : ∀ x ∈ C₁.U, π x = π b + C₁.φ x i0 :=
          fun x hx => hpab ▸ hsubm₁ x hx.1
        have hπ_bnd : ∀ x ∈ C₁.U, ‖π x - π b‖ < r₂ := fun x hx => by
          rw [hsubm₁' x hx, add_sub_cancel_left]
          exact lt_of_le_of_lt (norm_le_pi_norm (C₁.φ x) i0)
            (lt_of_lt_of_le (mem_ball_zero_iff.mp hx.2) (min_le_right _ _))
        refine ⟨twoPtGoodChart hd hπ Z_def C₁ C₂ r₂ (π b) (hdisj_a hC₁_Ua) hV₂ hsubm₂ hπ_bnd
          (Or.inl hsubm₁'),
          Or.inr (Or.inr ⟨C₁, C₂, r₂, π b, _, hV₂, hsubm₂, hπ_bnd, _, rfl⟩),
          a, b, hab, hpab, haC₁, hbC₂, rfl⟩
    · by_cases hxp₀ : x₀ = p₀
      · subst hxp₀
        obtain ⟨v, hv, hπv, rfl⟩ := hall C_L hp₀_CL
        obtain ⟨k, hvk⟩ := Function.ne_iff.mp hv
        refine ⟨lefHilbGoodChart hd hπ Z_def C_L hlef_CL k, Or.inl ⟨k, rfl⟩, ?_, ?_⟩
        · rw [support_mkDoublePt, singleton_subset_iff]; exact hp₀_CL
        · intro a ha
          have hg := C_L.hol_coord k
          obtain ⟨_, hder⟩ := (modEqLinear_mkDoublePt hπ C_L hp₀_CL hv hπv
            ⟨C_L.U, C_L.open_U, hp₀_CL, hg⟩ ⟨C_L.U, C_L.open_U, hp₀_CL, hg⟩).mp ha
          rw [C_L.fderiv_coord_ψ (C_L.maps_φ hp₀_CL) k] at hder
          exact hvk (by simpa using hder)
      · obtain ⟨C, r, hr, hV, _, hxC, hφx, hsubm⟩ :=
          exists_submersion_chart (by omega) hπ (hreg_of_ne hxp₀) isOpen_univ (mem_univ x₀)
        obtain ⟨v, hv, hπv, rfl⟩ := hall C hxC
        have hvi0 : v i0 = 0 := by
          have hev : (π ∘ C.ψ) =ᶠ[𝓝 (C.φ x₀)] fun z : CSpace d => π x₀ + z i0 :=
            eventually_of_mem (C.open_V.mem_nhds (C.maps_φ hxC)) fun z hz => by
              change π (C.ψ z) = _; rw [hsubm _ (C.maps_ψ hz), C.right_inv z hz]
          rw [((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
            i0).hasFDerivAt.const_add (π x₀) |>.congr_of_eventuallyEq hev).fderiv] at hπv
          exact hπv
        obtain ⟨k, hvk⟩ := Function.ne_iff.mp hv
        have hk0 : k ≠ i0 := fun e => hvk (e ▸ hvi0)
        refine ⟨submHilbGoodChart hd hπ Z_def C (π x₀) hsubm k hk0,
          Or.inr (Or.inl ⟨C, π x₀, hsubm, k, hk0, rfl⟩), ?_, ?_⟩
        · rw [support_mkDoublePt, singleton_subset_iff]; exact hxC
        · intro a ha
          have hg := C.hol_coord k
          obtain ⟨_, hder⟩ := (modEqLinear_mkDoublePt hπ C hxC hv hπv
            ⟨C.U, C.open_U, hxC, hg⟩ ⟨C.U, C.open_U, hxC, hg⟩).mp ha
          rw [C.fderiv_coord_ψ (C.maps_φ hxC) k] at hder
          exact hvk (by simpa using hder)
  -- Universal overlap lemma for any `G₁, G₂ ∈ 𝒢`:
  have hoverlap : ∀ G₁ G₂ : GoodChart d E π,
      IsOpen (G₁.pe.symm.trans G₂.pe).source ∧
      DifferentiableOn ℂ (G₁.pe.symm.trans G₂.pe) (G₁.pe.symm.trans G₂.pe).source := by
    intro G₁ G₂
    have hloc : ∀ p ∈ (G₁.pe.symm.trans G₂.pe).source,
        ∃ S' : Set (CSpace (2 * d - 1)), IsOpen S' ∧ p ∈ S' ∧
          S' ⊆ (G₁.pe.symm.trans G₂.pe).source ∧
          DifferentiableOn ℂ (G₂.pe ∘ G₁.pe.symm) S' := fun p hp => by
      obtain ⟨S', hS', hp', hS't, hmaps, hdiff⟩ :=
        G₂.to_hol G₁.open_target G₁.inv_family p hp.1 hp.2
      exact ⟨S', hS', hp', fun q hq => ⟨hS't hq, hmaps hq⟩, hdiff⟩
    refine ⟨isOpen_iff_mem_nhds.mpr fun p hp =>
        let ⟨S', oS, mp, sub, _⟩ := hloc p hp; Filter.mem_of_superset (oS.mem_nhds mp) sub,
      fun p hp =>
        let ⟨S', oS, mp, sub, hd'⟩ := hloc p hp
        ((hd' p mp).differentiableAt (oS.mem_nhds mp)).differentiableWithinAt⟩
  -- Build `ChartedSpaceCore` on `Hilb2Rel d E π`!
  let core : ChartedSpaceCore (CSpace (2 * d - 1)) (Hilb2Rel d E π) :=
    { atlas := (GoodChart.pe '' 𝒢)
      chartAt := fun Z => (hcover Z).choose.pe
      mem_chart_source := fun Z => (hcover Z).choose_spec.2
      chart_mem_atlas := fun Z => ⟨(hcover Z).choose, (hcover Z).choose_spec.1, rfl⟩
      open_source := by
        rintro _ _ ⟨G₁, _, rfl⟩ ⟨G₂, _, rfl⟩; exact (hoverlap G₁ G₂).1
      continuousOn_toFun := by
        rintro _ _ ⟨G₁, _, rfl⟩ ⟨G₂, _, rfl⟩; exact (hoverlap G₁ G₂).2.continuousOn }
  let instTop : TopologicalSpace (Hilb2Rel d E π) := core.toTopologicalSpace
  let instChart : ChartedSpace (CSpace (2 * d - 1)) (Hilb2Rel d E π) := core.toChartedSpace
  -- Every chart in `atlas` is `core.openPartialHomeomorph G.pe hG` for some `G ∈ 𝒢`
  have hmem_atlas : ∀ e ∈ atlas (CSpace (2 * d - 1)) (Hilb2Rel d E π),
      ∃ (G : GoodChart d E π) (hG : G.pe ∈ core.atlas),
        G ∈ 𝒢 ∧ e = core.openPartialHomeomorph G.pe hG := by
    intro e he
    change e ∈ ⋃ (pe : _) (hpe : pe ∈ core.atlas), {core.openPartialHomeomorph pe hpe} at he
    obtain ⟨pe, he⟩ := mem_iUnion.mp he
    obtain ⟨hpe, he⟩ := mem_iUnion.mp he
    rw [mem_singleton_iff] at he; subst he
    obtain ⟨G, hG𝒢, rfl⟩ := hpe
    exact ⟨G, ⟨G, hG𝒢, rfl⟩, hG𝒢, rfl⟩
  -- 1. `IsManifold (cModel (2 * d - 1)) ∞ (Hilb2Rel d E π)`!
  have hManif : IsManifold (cModel (2 * d - 1)) ∞ (Hilb2Rel d E π) := by
    refine isManifold_of_contDiffOn (cModel (2 * d - 1)) ∞ (Hilb2Rel d E π) fun e₁ e₂ he₁ he₂ => ?_
    obtain ⟨G₁, _, _, rfl⟩ := hmem_atlas e₁ he₁
    obtain ⟨G₂, _, _, rfl⟩ := hmem_atlas e₂ he₂
    obtain ⟨ho, hd'⟩ := hoverlap G₁ G₂
    change ContDiffOn ℂ ∞ (G₁.pe.symm.trans G₂.pe)
      ((G₁.pe.symm.trans G₂.pe).source ∩ range (id : CSpace (2 * d - 1) → CSpace (2 * d - 1)))
    rw [range_id, inter_univ]
    exact hol_contDiffOn_pi ho hd'
  -- Helper: each `G ∈ 𝒢` gives an `OpenPartialHomeomorph` that is biholomorphic!
  have hG_oph : ∀ {G : GoodChart d E π} (hG : G ∈ 𝒢),
      let e := core.openPartialHomeomorph G.pe ⟨G, hG, rfl⟩
      e ∈ atlas (CSpace (2 * d - 1)) (Hilb2Rel d E π) ∧
      MDifferentiableOn (cModel (2 * d - 1)) (cModel (2 * d - 1)) e e.source ∧
      MDifferentiableOn (cModel (2 * d - 1)) (cModel (2 * d - 1)) e.symm e.target := by
    intro G hG e
    have hat : e ∈ atlas (CSpace (2 * d - 1)) (Hilb2Rel d E π) := by
      change e ∈ ⋃ (pe : _) (hpe : pe ∈ core.atlas), {core.openPartialHomeomorph pe hpe}
      exact mem_iUnion.mpr ⟨G.pe, mem_iUnion.mpr ⟨⟨G, hG, rfl⟩, mem_singleton _⟩⟩
    refine ⟨hat,
      (contMDiffOn_of_mem_maximalAtlas (I := cModel (2 * d - 1)) (n := ∞)
        (IsManifold.subset_maximalAtlas hat)).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas (I := cModel (2 * d - 1)) (n := ∞)
        (IsManifold.subset_maximalAtlas hat)).mdifferentiableOn (by simp)⟩
  -- Helper: openness criterion via charts in `𝒢`
  have hisOpen_of_charts : ∀ W : Set (Hilb2Rel d E π),
      (∀ G ∈ 𝒢, IsOpen (G.pe.target ∩ G.pe.symm ⁻¹' W)) → IsOpen W := fun W hW => by
    refine isOpen_iff_mem_nhds.mpr fun Z hZ => ?_
    let G := (hcover Z).choose
    have hG : G ∈ 𝒢 := (hcover Z).choose_spec.1
    have hZs : Z ∈ G.pe.source := (hcover Z).choose_spec.2
    let e := core.openPartialHomeomorph G.pe ⟨G, hG, rfl⟩
    have ho : IsOpen (e.source ∩ e ⁻¹' (G.pe.target ∩ G.pe.symm ⁻¹' W)) :=
      e.continuousOn.isOpen_inter_preimage e.open_source (hW G hG)
    have hZm : Z ∈ e.source ∩ e ⁻¹' (G.pe.target ∩ G.pe.symm ⁻¹' W) :=
      ⟨hZs, G.pe.map_source hZs, by change G.pe.symm (G.pe Z) ∈ W; rwa [G.pe.left_inv hZs]⟩
    refine Filter.mem_of_superset (ho.mem_nhds hZm) fun Y hY => ?_
    have := hY.2.2; change G.pe.symm (G.pe Y) ∈ W at this; rwa [G.pe.left_inv hY.1] at this
  -- 2. `T2Space (Hilb2Rel d E π)`!
  have hopen_sub : ∀ {U : Set E}, IsOpen U → IsOpen {Z : Hilb2Rel d E π | Support Z ⊆ U} :=
    fun {U} hU => hisOpen_of_charts _ fun G _ => isOpen_iff_mem_nhds.mpr fun p hp => by
      obtain ⟨S₁, o₁, m₁, h1⟩ := (G.inv_family p hp.1).1 U hU hp.2
      exact Filter.mem_of_superset ((G.open_target.inter o₁).mem_nhds ⟨hp.1, m₁⟩)
        fun q hq => ⟨hq.1, h1 q hq⟩
  have hopen_hit : ∀ {U : Set E}, IsOpen U →
      IsOpen {Z : Hilb2Rel d E π | (Support Z ∩ U).Nonempty} :=
    fun {U} hU => hisOpen_of_charts _ fun G _ => G.open_hit hU
  have hT2 : T2Space (Hilb2Rel d E π) := ⟨fun Z₁ Z₂ hne => by
    by_cases hsupp : Support Z₁ = Support Z₂
    · -- Same support: cannot be 2 distinct points (unique ideal!), so must be a single point `x₀`
      rcases hilb2_trichotomy hπ Z₁ with ⟨x₁, x₂, h12, hp12, rfl⟩ | ⟨x₀, hs1, _, hall1⟩
      · exfalso; apply hne
        rcases hilb2_trichotomy hπ Z₂ with ⟨y₁, y₂, hy12, hpy12, rfl⟩ | ⟨y₀, hs2, _, _⟩
        · rw [support_mkTwoPt, support_mkTwoPt] at hsupp
          exact mkTwoPt_eq_of_set hπ h12 hp12 hy12 hpy12 fun x => by
            simpa using Set.ext_iff.mp hsupp x
        · rw [support_mkTwoPt, hs2] at hsupp
          have h1 : x₁ = y₀ := by
            have hm : x₁ ∈ ({y₀} : Set E) := hsupp ▸ mem_insert x₁ {x₂}; simpa using hm
          have h2 : x₂ = y₀ := by
            have hm : x₂ ∈ ({y₀} : Set E) := hsupp ▸ mem_insert_of_mem x₁ (mem_singleton x₂)
            simpa using hm
          exact (h12 (h1.trans h2.symm)).elim
      · rcases hilb2_trichotomy hπ Z₂ with ⟨y₁, y₂, hy12, _, rfl⟩ | ⟨y₀, hs2, _, hall2⟩
        · exfalso
          rw [hs1, support_mkTwoPt] at hsupp
          have h1 : y₁ = x₀ := by
            have hm : y₁ ∈ ({x₀} : Set E) := hsupp.symm ▸ mem_insert y₁ {y₂}; simpa using hm
          have h2 : y₂ = x₀ := by
            have hm : y₂ ∈ ({x₀} : Set E) := hsupp.symm ▸ mem_insert_of_mem y₁ (mem_singleton y₂)
            simpa using hm
          exact hy12 (h1.trans h2.symm)
        · have hxy : x₀ = y₀ := by simpa [hs1, hs2] using hsupp
          subst y₀
          -- Helper: given two charts `G₁, G₂ ∈ 𝒢`, if `Z₁, Z₂ ∈ G₁.pe.source` separate via `G₁`!
          have hsep_same : ∀ {G : GoodChart d E π}, G ∈ 𝒢 →
              Z₁ ∈ G.pe.source → Z₂ ∈ G.pe.source →
              ∃ W₁ W₂ : Set (Hilb2Rel d E π), IsOpen W₁ ∧ IsOpen W₂ ∧
                Z₁ ∈ W₁ ∧ Z₂ ∈ W₂ ∧ Disjoint W₁ W₂ := fun {G} hG h1 h2 => by
            let e := core.openPartialHomeomorph G.pe ⟨G, hG, rfl⟩
            have hpne : e Z₁ ≠ e Z₂ := fun he =>
              hne (by rw [← e.left_inv h1, ← e.left_inv h2, he])
            obtain ⟨A, B, oA, oB, mA, mB, dAB⟩ := t2_separation hpne
            exact ⟨e.source ∩ e ⁻¹' A, e.source ∩ e ⁻¹' B,
              e.continuousOn.isOpen_inter_preimage e.open_source oA,
              e.continuousOn.isOpen_inter_preimage e.open_source oB,
              ⟨h1, mA⟩, ⟨h2, mB⟩,
              disjoint_left.mpr fun _ ha hb => dAB.le_bot ⟨ha.2, hb.2⟩⟩
          -- Otherwise `v₁ k₁ ≠ 0 = v₂ k₁` and `v₂ k₂ ≠ 0 = v₁ k₂`; separate by `|u_{k₂}| < 1`
          -- vs `|u'_{k₁}| < 1` (since on overlap `u_{k₂} * u'_{k₁} = 1`!)
          have hsep_chart : ∀ (C : ChartData d E) (hxC : x₀ ∈ C.U)
              (v₁ v₂ : CSpace d) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
              (hp₁ : fderiv ℂ (π ∘ C.ψ) (C.φ x₀) v₁ = 0)
              (hp₂ : fderiv ℂ (π ∘ C.ψ) (C.φ x₀) v₂ = 0)
              (hZ₁ : Z₁ = mkDoublePt hπ C hxC hv₁ hp₁)
              (hZ₂ : Z₂ = mkDoublePt hπ C hxC hv₂ hp₂)
              (mkG : ∀ k : Fin d, (v₁ k ≠ 0 ∨ v₂ k ≠ 0) →
                ∃ G ∈ 𝒢, G.pe.source =
                  {Z | Support Z ⊆ C.U ∧
                    ∀ a : ℂ, ¬ ModEqLinear Z (fun y => C.φ y k) (fun y => C.φ y k) a 0}),
              ∃ W₁ W₂ : Set (Hilb2Rel d E π), IsOpen W₁ ∧ IsOpen W₂ ∧
                Z₁ ∈ W₁ ∧ Z₂ ∈ W₂ ∧ Disjoint W₁ W₂ := by
            intro C hxC v₁ v₂ hv₁ hv₂ hp₁ hp₂ hZ₁ hZ₂ mkG
            have hmemG : ∀ {v : CSpace d} (hv : v ≠ 0) (hp : fderiv ℂ (π ∘ C.ψ) (C.φ x₀) v = 0)
                {k : Fin d}, v k ≠ 0 →
                mkDoublePt hπ C hxC hv hp ∈
                  {Z | Support Z ⊆ C.U ∧
                    ∀ a : ℂ, ¬ ModEqLinear Z (fun y => C.φ y k) (fun y => C.φ y k) a 0} := by
              intro v hv hp k hvk
              refine ⟨by rw [support_mkDoublePt, singleton_subset_iff]; exact hxC, fun a ha => ?_⟩
              have hg := C.hol_coord k
              obtain ⟨_, hdr⟩ := (modEqLinear_mkDoublePt hπ C hxC hv hp
                ⟨C.U, C.open_U, hxC, hg⟩ ⟨C.U, C.open_U, hxC, hg⟩).mp ha
              rw [C.fderiv_coord_ψ (C.maps_φ hxC) k] at hdr
              exact hvk (by simpa using hdr)
            by_cases hboth : ∃ k : Fin d, v₁ k ≠ 0 ∧ v₂ k ≠ 0
            · obtain ⟨k, hk1, hk2⟩ := hboth
              obtain ⟨G, hG, hsrc⟩ := mkG k (Or.inl hk1)
              exact hsep_same hG (hsrc ▸ hZ₁ ▸ hmemG hv₁ hp₁ hk1)
                (hsrc ▸ hZ₂ ▸ hmemG hv₂ hp₂ hk2)
            · obtain ⟨k₁, hk₁⟩ := Function.ne_iff.mp hv₁
              obtain ⟨k₂, hk₂⟩ := Function.ne_iff.mp hv₂
              have hv₂k₁ : v₂ k₁ = 0 := by_contra fun h => hboth ⟨k₁, hk₁, h⟩
              have hv₁k₂ : v₁ k₂ = 0 := by_contra fun h => hboth ⟨k₂, h, hk₂⟩
              obtain ⟨G₁, hG₁, hsrc₁⟩ := mkG k₁ (Or.inl hk₁)
              obtain ⟨G₂, hG₂, hsrc₂⟩ := mkG k₂ (Or.inr hk₂)
              let slope : Fin d → Fin d → Hilb2Rel d E π → ℂ := fun ka kb Z =>
                if h : ∃ a b : ℂ, ModEqLinear Z (fun y => C.φ y ka) (fun y => C.φ y kb) a b
                then h.choose_spec.choose else 0
              have hslope_open : ∀ (ka kb : Fin d) (G : GoodChart d E π), G ∈ 𝒢 →
                  G.pe.source = {Z | Support Z ⊆ C.U ∧
                    ∀ a : ℂ, ¬ ModEqLinear Z (fun y => C.φ y ka) (fun y => C.φ y ka) a 0} →
                  IsOpen {Z ∈ G.pe.source | ‖slope ka kb Z‖ < 1} := by
                intro ka kb G hG hsrc
                let e := core.openPartialHomeomorph G.pe ⟨G, hG, rfl⟩
                suffices htp : IsOpen {p ∈ G.pe.target | ‖slope ka kb (G.pe.symm p)‖ < 1} by
                  have ho := e.continuousOn.isOpen_inter_preimage e.open_source htp
                  convert ho using 1; ext Z; constructor
                  · rintro ⟨hZs, hlt⟩
                    exact ⟨hZs, e.mapsTo hZs, by
                      change ‖slope ka kb (e.symm (e Z))‖ < 1; rwa [e.left_inv hZs]⟩
                  · rintro ⟨hZs, _, hlt⟩
                    change ‖slope ka kb (e.symm (e Z))‖ < 1 at hlt
                    rw [e.left_inv hZs] at hlt; exact ⟨hZs, hlt⟩
                refine isOpen_iff_mem_nhds.mpr fun p ⟨hp, hlt⟩ => ?_
                have hsp : G.pe.symm p ∈ G.pe.source := G.pe.map_target hp
                rw [hsrc] at hsp
                obtain ⟨S', oS', mp', subS', hgenS', hexpS'⟩ :=
                  family_change_gen G.open_target G.inv_family hp C.open_U (C.hol_coord ka)
                    hsp.1 hsp.2
                obtain ⟨S₁, α, β, oS₁, mp₁, subS₁, _, hβ, hmod⟩ :=
                  hexpS' C.U (fun y => C.φ y kb) C.open_U (C.hol_coord kb) hsp.1
                have hβeq : ∀ q ∈ S₁, slope ka kb (G.pe.symm q) = β q := fun q hq => by
                  have hex : ∃ a b : ℂ, ModEqLinear (G.pe.symm q)
                      (fun y => C.φ y ka) (fun y => C.φ y kb) a b := ⟨α q, β q, hmod q hq⟩
                  simp only [slope, hex, ↓reduceDIte]
                  exact (modEqLinear_unique (hgenS' q (subS₁ hq)).2
                    hex.choose_spec.choose_spec (hmod q hq)).2
                have ho₁ : IsOpen (S₁ ∩ {q | ‖β q‖ < 1}) :=
                  hβ.continuousOn.isOpen_inter_preimage oS₁
                    (isOpen_lt continuous_norm continuous_const)
                exact Filter.mem_of_superset
                  (ho₁.mem_nhds ⟨mp₁, by show ‖β p‖ < 1; rwa [← hβeq p mp₁]⟩)
                  fun q ⟨hq1, hq2⟩ => ⟨subS' (subS₁ hq1), by show ‖slope ka kb (G.pe.symm q)‖ < 1; rwa [hβeq q hq1]⟩
              have hslope_zero : ∀ {v : CSpace d} (hv : v ≠ 0)
                  (hp : fderiv ℂ (π ∘ C.ψ) (C.φ x₀) v = 0) (ka kb : Fin d),
                  v ka ≠ 0 → v kb = 0 →
                  slope ka kb (mkDoublePt hπ C hxC hv hp) = 0 := by
                intro v hv hp ka kb hvka hvkb
                have h0mod : ModEqLinear (mkDoublePt hπ C hxC hv hp)
                    (fun y => C.φ y ka) (fun y => C.φ y kb) (C.φ x₀ kb) 0 :=
                  (modEqLinear_mkDoublePt hπ C hxC hv hp
                    ⟨C.U, C.open_U, hxC, C.hol_coord ka⟩
                    ⟨C.U, C.open_U, hxC, C.hol_coord kb⟩).mpr
                    ⟨by simp, by rw [C.fderiv_coord_ψ (C.maps_φ hxC) kb]; simp [hvkb]⟩
                have hex : ∃ a b, ModEqLinear (mkDoublePt hπ C hxC hv hp)
                    (fun y => C.φ y ka) (fun y => C.φ y kb) a b := ⟨_, 0, h0mod⟩
                simp only [slope, hex, ↓reduceDIte]
                exact (modEqLinear_unique (hmemG hv hp hvka).2
                  hex.choose_spec.choose_spec h0mod).2
              refine ⟨{Z ∈ G₁.pe.source | ‖slope k₁ k₂ Z‖ < 1},
                {Z ∈ G₂.pe.source | ‖slope k₂ k₁ Z‖ < 1},
                hslope_open k₁ k₂ G₁ hG₁ hsrc₁, hslope_open k₂ k₁ G₂ hG₂ hsrc₂,
                ⟨hsrc₁ ▸ hZ₁ ▸ hmemG hv₁ hp₁ hk₁,
                  by rw [hZ₁, hslope_zero hv₁ hp₁ k₁ k₂ hk₁ hv₁k₂, norm_zero]; exact zero_lt_one⟩,
                ⟨hsrc₂ ▸ hZ₂ ▸ hmemG hv₂ hp₂ hk₂,
                  by rw [hZ₂, hslope_zero hv₂ hp₂ k₂ k₁ hk₂ hv₂k₁, norm_zero]; exact zero_lt_one⟩,
                disjoint_left.mpr fun Z ⟨hZ1s, hlt1⟩ ⟨hZ2s, hlt2⟩ => ?_⟩
              rw [hsrc₁] at hZ1s; rw [hsrc₂] at hZ2s
              obtain ⟨c, u, σ, huk1, hin, hf2, hf0, rfl⟩ :=
                extract_localHilb_params hπ C k₁ hZ1s.1 hZ1s.2
              have hm12 := (mkLocalHilb_modEq_coords hπ C k₁ c u σ huk1 hin hf2 hf0).2 k₂
              have hex1 : ∃ a b, ModEqLinear _ (fun y => C.φ y k₁) (fun y => C.φ y k₂) a b :=
                ⟨_, _, hm12⟩
              have hs1_eq : slope k₁ k₂ (mkLocalHilb hπ C k₁ c u σ huk1 hin hf2 hf0) = u k₂ := by
                simp only [slope, hex1, ↓reduceDIte]
                exact (modEqLinear_unique hZ1s.2 hex1.choose_spec.choose_spec hm12).2
              have huk2 : u k₂ ≠ 0 := fun h0 => hZ2s.2 (c k₂) fun x hx => by
                have hmx := hm12 x hx
                rw [h0, zero_mul, sub_zero] at hmx
                exact germInIdeal_congr hmx
                  ⟨C.U, C.open_U, hZ1s.1 hx, ((C.hol_coord k₂).sub mdifferentiableOn_const).sub
                    (mdifferentiableOn_const.mul (C.hol_coord k₂))⟩
                  (Eventually.of_forall fun _ => by ring)
              have hm21 : ModEqLinear (mkLocalHilb hπ C k₁ c u σ huk1 hin hf2 hf0)
                  (fun y => C.φ y k₂) (fun y => C.φ y k₁)
                  (c k₁ - (u k₂)⁻¹ * c k₂) (u k₂)⁻¹ := fun x hx => by
                have hm := germInIdeal_const_mul (-(u k₂)⁻¹) (hm12 x hx)
                exact germInIdeal_congr hm
                  ⟨C.U, C.open_U, hZ1s.1 hx, ((C.hol_coord k₁).sub mdifferentiableOn_const).sub
                    (mdifferentiableOn_const.mul (C.hol_coord k₂))⟩
                  (Eventually.of_forall fun _ => by field_simp [huk2]; ring)
              have hex2 : ∃ a b, ModEqLinear _ (fun y => C.φ y k₂) (fun y => C.φ y k₁) a b :=
                ⟨_, _, hm21⟩
              have hs2_eq : slope k₂ k₁ (mkLocalHilb hπ C k₁ c u σ huk1 hin hf2 hf0) =
                  (u k₂)⁻¹ := by
                simp only [slope, hex2, ↓reduceDIte]
                exact (modEqLinear_unique hZ2s.2 hex2.choose_spec.choose_spec hm21).2
              rw [hs1_eq] at hlt1; rw [hs2_eq, norm_inv] at hlt2
              have hprod : 1 = ‖u k₂‖ * ‖u k₂‖⁻¹ :=
                (mul_inv_cancel₀ (norm_pos_iff.mpr huk2).ne').symm
              nlinarith [mul_lt_mul'' hlt1 hlt2 (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))]
          by_cases hxp₀ : x₀ = p₀
          · subst hxp₀
            obtain ⟨v₁, hv₁, hp₁, hZ₁⟩ := hall1 C_L hp₀_CL
            obtain ⟨v₂, hv₂, hp₂, hZ₂⟩ := hall2 C_L hp₀_CL
            exact hsep_chart C_L hp₀_CL v₁ v₂ hv₁ hv₂ hp₁ hp₂ hZ₁ hZ₂ fun k _ =>
              ⟨lefHilbGoodChart hd hπ Z_def C_L hlef_CL k, Or.inl ⟨k, rfl⟩, rfl⟩
          · obtain ⟨C, _, _, _, _, hxC, _, hsubm⟩ :=
              exists_submersion_chart (by omega) hπ (hreg_of_ne hxp₀) isOpen_univ (mem_univ x₀)
            obtain ⟨v₁, hv₁, hp₁, hZ₁⟩ := hall1 C hxC
            obtain ⟨v₂, hv₂, hp₂, hZ₂⟩ := hall2 C hxC
            have hvi0 : ∀ {v : CSpace d}, fderiv ℂ (π ∘ C.ψ) (C.φ x₀) v = 0 → v i0 = 0 :=
              fun {v} hpv => by
                have hev : (π ∘ C.ψ) =ᶠ[𝓝 (C.φ x₀)] fun z : CSpace d => π x₀ + z i0 :=
                  eventually_of_mem (C.open_V.mem_nhds (C.maps_φ hxC)) fun z hz => by
                    change π (C.ψ z) = _; rw [hsubm _ (C.maps_ψ hz), C.right_inv z hz]
                rwa [((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
                  i0).hasFDerivAt.const_add (π x₀) |>.congr_of_eventuallyEq hev).fderiv] at hpv
            exact hsep_chart C hxC v₁ v₂ hv₁ hv₂ hp₁ hp₂ hZ₁ hZ₂ fun k hk => by
              have hk0 : k ≠ i0 := fun e =>
                hk.elim (fun h => h (e ▸ hvi0 hp₁)) (fun h => h (e ▸ hvi0 hp₂))
              exact ⟨submHilbGoodChart hd hπ Z_def C (π x₀) hsubm k hk0,
                Or.inr (Or.inl ⟨C, π x₀, hsubm, k, hk0, rfl⟩), rfl⟩
    · -- Distinct finite supports: separate a point `x ∈ S₁ \ S₂` (or `S₂ \ S₁`) from the other!
      have hsep_supp : ∀ (A B : Hilb2Rel d E π) (x : E),
          x ∈ Support A → x ∉ Support B →
          ∃ W_A W_B : Set (Hilb2Rel d E π), IsOpen W_A ∧ IsOpen W_B ∧
            A ∈ W_A ∧ B ∈ W_B ∧ Disjoint W_A W_B := by
        intro A B x hxA hxB
        have hfin : (Support B).Finite := B.finite_support
        have hpair : ∀ y : E, ∃ U_y V_y : Set E,
            y ∈ Support B → IsOpen U_y ∧ IsOpen V_y ∧ x ∈ U_y ∧ y ∈ V_y ∧ Disjoint U_y V_y :=
          fun y => by
            by_cases hy : y ∈ Support B
            · obtain ⟨U_y, V_y, h⟩ := t2_separation (fun e : x = y => hxB (e ▸ hy))
              exact ⟨U_y, V_y, fun _ => h⟩
            · exact ⟨univ, univ, fun h => absurd h hy⟩
        choose U_y V_y hUV using hpair
        let Ux : Set E := ⋂ y ∈ Support B, U_y y
        let VB : Set E := ⋃ y ∈ Support B, V_y y
        have hUx : IsOpen Ux := hfin.isOpen_biInter fun y hy => (hUV y hy).1
        have hVB : IsOpen VB := isOpen_biUnion fun y hy => (hUV y hy).2.1
        have hxUx : x ∈ Ux := mem_iInter₂.mpr fun y hy => (hUV y hy).2.2.1
        have hBVB : Support B ⊆ VB := fun y hy => mem_iUnion₂.mpr ⟨y, hy, (hUV y hy).2.2.2.1⟩
        have hdisj : Disjoint Ux VB := disjoint_left.mpr fun z hzU hzV => by
          obtain ⟨y, hy, hzVy⟩ := mem_iUnion₂.mp hzV
          exact (hUV y hy).2.2.2.2.le_bot ⟨(mem_iInter₂.mp hzU) y hy, hzVy⟩
        exact ⟨{Z | (Support Z ∩ Ux).Nonempty}, {Z | Support Z ⊆ VB},
          hopen_hit hUx, hopen_sub hVB, ⟨x, hxA, hxUx⟩, hBVB,
          disjoint_left.mpr fun Z ⟨z, hzS, hzU⟩ hsub => hdisj.le_bot ⟨hzU, hsub hzS⟩⟩
      by_cases hsub12 : Support Z₁ ⊆ Support Z₂
      · have hnot21 : ¬ Support Z₂ ⊆ Support Z₁ := fun h21 => hsupp (Subset.antisymm hsub12 h21)
        obtain ⟨x, hx2, hx1⟩ := not_subset.mp hnot21
        obtain ⟨W₂, W₁, o₂, o₁, m₂, m₁, d21⟩ := hsep_supp Z₂ Z₁ x hx2 hx1
        exact ⟨W₁, W₂, o₁, o₂, m₁, m₂, d21.symm⟩
      · obtain ⟨x, hx1, hx2⟩ := not_subset.mp hsub12
        exact hsep_supp Z₁ Z₂ x hx1 hx2⟩
  -- 3. Douady/Hilbert universal property: `MDifferentiableOn ↔ IsHolomorphicFamily`!
  have hUniv : ∀ (m : ℕ) (S : Set (CSpace m)), IsOpen S →
      ∀ γ : CSpace m → Hilb2Rel d E π,
        MDifferentiableOn (cModel m) (cModel (2 * d - 1)) γ S ↔
          IsHolomorphicFamily S γ := fun m S hS γ => by
    constructor
    · intro hγ
      refine isHolomorphicFamily_of_local fun s₀ hs₀ => ?_
      let G := (hcover (γ s₀)).choose
      have hG : G ∈ 𝒢 := (hcover (γ s₀)).choose_spec.1
      have hmem : γ s₀ ∈ G.pe.source := (hcover (γ s₀)).choose_spec.2
      let e := core.openPartialHomeomorph G.pe ⟨G, hG, rfl⟩
      obtain ⟨_, he_hol, _⟩ := hG_oph hG
      let S' : Set (CSpace m) := S ∩ γ ⁻¹' e.source
      have hS' : IsOpen S' := hγ.continuousOn.isOpen_inter_preimage hS e.open_source
      have hcomp : DifferentiableOn ℂ (G.pe ∘ γ) S' := by
        rw [← mdifferentiableOn_iff_differentiableOn]
        exact he_hol.comp (hγ.mono inter_subset_left) fun _ hs => hs.2
      have hpull := isHolomorphicFamily_pullback hS' G.inv_family hcomp
        (fun _ hs => G.pe.map_source hs.2)
      exact ⟨S', hS', ⟨hs₀, hmem⟩, inter_subset_left,
        isHolomorphicFamily_congr hpull fun s hs => G.pe.left_inv hs.2⟩
    · intro hγ s₀ hs₀
      let G := (hcover (γ s₀)).choose
      have hG : G ∈ 𝒢 := (hcover (γ s₀)).choose_spec.1
      have hmem : γ s₀ ∈ G.pe.source := (hcover (γ s₀)).choose_spec.2
      obtain ⟨S', hS', hs₀', _, hmaps, hdiff⟩ := G.to_hol hS hγ s₀ hs₀ hmem
      let e := core.openPartialHomeomorph G.pe ⟨G, hG, rfl⟩
      obtain ⟨_, _, hsymm_hol⟩ := hG_oph hG
      have hmd : MDifferentiableOn (cModel m) (cModel (2 * d - 1)) γ S' :=
        (hsymm_hol.comp (mdifferentiableOn_iff_differentiableOn.mpr hdiff)
          fun s hs => G.pe.map_source (hmaps hs)).congr fun s hs =>
            (G.pe.left_inv (hmaps hs)).symm
      exact ((hmd s₀ hs₀').mdifferentiableAt (hS'.mem_nhds hs₀')).mdifferentiableWithinAt
  -- 4. `IsMorseBottNodalDegeneration d hilbProj`!
  have hchart_crit : ∀ {G : GoodChart d E π} (hG : G ∈ 𝒢) {Z : Hilb2Rel d E π}
      (hZ : Z ∈ G.pe.source),
      IsCriticalPoint (2 * d - 1) (hilbProj (d := d) (E := E) (π := π)) Z ↔
        fderiv ℂ (hilbProj ∘ G.pe.symm) (G.pe Z) = 0 := by
    intro G hG Z hZ
    let e := core.openPartialHomeomorph G.pe ⟨G, hG, rfl⟩
    obtain ⟨_, he_hol, hsymm_hol⟩ := hG_oph hG
    have hp : G.pe Z ∈ G.pe.target := G.pe.map_source hZ
    have hfd_p : DifferentiableAt ℂ (hilbProj ∘ G.pe.symm) (G.pe Z) :=
      (G.proj_hol (G.pe Z) hp).differentiableAt (G.open_target.mem_nhds hp)
    have hmd_e : MDifferentiableAt (cModel (2 * d - 1)) (cModel (2 * d - 1)) e Z :=
      (he_hol Z hZ).mdifferentiableAt (e.open_source.mem_nhds hZ)
    have hmd_s : MDifferentiableAt (cModel (2 * d - 1)) (cModel (2 * d - 1)) e.symm (G.pe Z) :=
      (hsymm_hol (G.pe Z) hp).mdifferentiableAt (G.open_target.mem_nhds hp)
    have hev1 : (hilbProj : Hilb2Rel d E π → ℂ) =ᶠ[𝓝 Z] (hilbProj ∘ G.pe.symm) ∘ e :=
      eventually_of_mem (e.open_source.mem_nhds hZ) fun Y hY =>
        congrArg hilbProj (G.pe.left_inv hY).symm
    have hmd_proj : MDifferentiableAt (cModel (2 * d - 1)) 𝓘(ℂ, ℂ) hilbProj Z :=
      (hfd_p.mdifferentiableAt.comp Z hmd_e).congr_of_eventuallyEq hev1
    constructor
    · intro hc
      change mfderiv (cModel (2 * d - 1)) 𝓘(ℂ, ℂ) hilbProj Z = 0 at hc
      have hmf : mfderiv (cModel (2 * d - 1)) 𝓘(ℂ, ℂ) (hilbProj ∘ e.symm) (G.pe Z) = 0 := by
        have hzeq : e.symm (G.pe Z) = Z := G.pe.left_inv hZ
        have hmd' : MDifferentiableAt (cModel (2 * d - 1)) 𝓘(ℂ, ℂ) hilbProj (e.symm (G.pe Z)) :=
          hzeq.symm ▸ hmd_proj
        have hc' : mfderiv (cModel (2 * d - 1)) 𝓘(ℂ, ℂ) hilbProj (e.symm (G.pe Z)) = 0 := by
          rw [hzeq]; exact hc
        exact (mfderiv_comp (G.pe Z) hmd' hmd_s).trans
          ((congrArg (fun L => L.comp (mfderiv (cModel (2 * d - 1)) (cModel (2 * d - 1)) e.symm (G.pe Z))) hc').trans
            (ContinuousLinearMap.zero_comp _))
      exact hfd_p.hasFDerivAt.hasMFDerivAt.mfderiv.symm.trans hmf
    · intro hf0
      change mfderiv (cModel (2 * d - 1)) 𝓘(ℂ, ℂ) hilbProj Z = 0
      have hmfp : mfderiv (cModel (2 * d - 1)) 𝓘(ℂ, ℂ) (hilbProj ∘ G.pe.symm) (e Z) = 0 :=
        hfd_p.hasFDerivAt.hasMFDerivAt.mfderiv.trans hf0
      exact hev1.mfderiv_eq.trans ((mfderiv_comp Z hfd_p.mdifferentiableAt hmd_e).trans
        ((congrArg (fun L => L.comp (mfderiv (cModel (2 * d - 1)) (cModel (2 * d - 1)) e Z)) hmfp).trans
          (ContinuousLinearMap.zero_comp _)))
  have hproj_mdiff : MDifferentiable (cModel (2 * d - 1)) 𝓘(ℂ, ℂ)
      (hilbProj (d := d) (E := E) (π := π)) := fun Z => by
    let G := (hcover Z).choose
    have hG : G ∈ 𝒢 := (hcover Z).choose_spec.1
    have hZ : Z ∈ G.pe.source := (hcover Z).choose_spec.2
    let e := core.openPartialHomeomorph G.pe ⟨G, hG, rfl⟩
    obtain ⟨_, he_hol, _⟩ := hG_oph hG
    have hp : G.pe Z ∈ G.pe.target := G.pe.map_source hZ
    have hfd_p : DifferentiableAt ℂ (hilbProj ∘ G.pe.symm) (G.pe Z) :=
      (G.proj_hol (G.pe Z) hp).differentiableAt (G.open_target.mem_nhds hp)
    have hev : (hilbProj : Hilb2Rel d E π → ℂ) =ᶠ[𝓝 Z] (hilbProj ∘ G.pe.symm) ∘ e :=
      eventually_of_mem (e.open_source.mem_nhds hZ) fun Y hY =>
        congrArg hilbProj (G.pe.left_inv hY).symm
    exact (hfd_p.mdifferentiableAt.comp Z
      ((he_hol Z hZ).mdifferentiableAt (e.open_source.mem_nhds hZ))).congr_of_eventuallyEq hev
  -- Witness that `Crit(hilbProj)` is nonempty: in `G₀ = lefHilbGoodChart ... i0`, take `c'=0, σ=0`
  -- and `u'` with a single entry `I` (so `1 + ∑ u'² = 1 + (-1) = 0`, all partials vanish, and `0 ∈ C_L.V`)!
  have hex_crit : ∃ Z : Hilb2Rel d E π, IsCriticalPoint (2 * d - 1) hilbProj Z := by
    let G₀ := lefHilbGoodChart hd hπ Z_def C_L hlef_CL i0
    have hG₀ : G₀ ∈ 𝒢 := Or.inl ⟨i0, rfl⟩
    let p_c : CSpace (2 * d - 1) := fun l => if l.1 = d - 1 then Complex.I else 0
    have hpc_tgt : p_c ∈ G₀.pe.target := by
      intro w hw
      have hσ0 : p_c ⟨2 * d - 2, by omega⟩ = 0 := by
        have : 2 * d - 2 ≠ d - 1 := by omega
        simp [p_c, this]
      have hw0 : w = 0 := eq_zero_of_pow_eq_zero (hw.trans hσ0)
      rw [hw0, zero_smul, add_zero]
      have hc0 : ∀ l : Fin (d - 1), p_c ⟨l.1, by omega⟩ = 0 := fun l => by
        have : l.1 ≠ d - 1 := by omega
        simp [p_c, this]
      suffices heq : (0 : CSpace d) ∈ C_L.V by
        convert heq using 1
        ext j; by_cases hj : j = i0
        · subst hj; simp [hc0]
        · dsimp only; rw [dif_neg hj]; exact hc0 _
      exact mem_ball_self hrL
    refine ⟨G₀.pe.symm p_c, ?_⟩
    rw [hchart_crit hG₀ (G₀.pe.map_target hpc_tgt), G₀.pe.right_inv hpc_tgt]
    let projF : CSpace (2 * d - 1) → ℂ := fun p =>
      phiModel (d - 1) (fun l => p ⟨l.1, by omega⟩)
        (fun l => p ⟨d - 1 + l.1, by omega⟩) (p ⟨2 * d - 2, by omega⟩)
    have hev : (hilbProj ∘ G₀.pe.symm) =ᶠ[𝓝 p_c] projF := by
      filter_upwards [G₀.open_target.mem_nhds hpc_tgt] with p hp
      change hilbProj (G₀.pe.symm p) = projF p
      set w : ℂ := (p ⟨2 * d - 2, by omega⟩) ^ ((1 : ℂ) / 2)
      have hw : w ^ 2 = p ⟨2 * d - 2, by omega⟩ := by
        simp only [w, ← Complex.cpow_nat_mul]
        rw [show (2 : ℕ) * ((1 : ℂ) / 2) = 1 from by norm_num, Complex.cpow_one]
      have hcard : Fintype.card {j : Fin d // j ≠ i0} = d - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      let idx : {j : Fin d // j ≠ i0} ≃ Fin (d - 1) := Fintype.equivFinOfCardEq hcard
      let cOf : CSpace d := fun j =>
        if hj : j = i0 then -∑ l : Fin (d - 1), p ⟨l.1, by omega⟩ * p ⟨d - 1 + l.1, by omega⟩
        else p ⟨(idx ⟨j, hj⟩).1, by omega⟩
      let uOf : CSpace d := fun j =>
        if hj : j = i0 then 1 else p ⟨d - 1 + (idx ⟨j, hj⟩).1, by omega⟩
      have hsp : C_L.ψ (cOf + w • uOf) ∈ Support (G₀.pe.symm p) := by
        dsimp only [G₀, lefHilbGoodChart, buildLocalHilbGoodChart, PartialEquiv.coe_symm_mk]
        split_ifs with hp'
        · rw [support_mkLocalHilb]; exact ⟨w, hw, rfl⟩
        · exact absurd hp hp'
      rw [hilbProj_eq_of_mem_support _ hsp, hlef_CL _ (C_L.maps_ψ (hp w hw)),
        C_L.right_inv _ (hp w hw)]
      have hsplit : ∀ f : Fin d → ℂ, (∑ i : Fin d, f i) =
          f i0 + ∑ l : Fin (d - 1), f (idx.symm l).1 := fun f => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; congr 1; symm
        exact Finset.sum_bij (fun l _ => (idx.symm l).1)
          (fun l _ => Finset.mem_erase.mpr ⟨(idx.symm l).2, Finset.mem_univ _⟩)
          (fun a _ b _ h => idx.symm.injective (Subtype.ext h))
          (fun j hj => ⟨idx ⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      have hexp : (∑ i : Fin d, (cOf i + w * uOf i) ^ 2) =
          (∑ i, (cOf i) ^ 2) + 2 * w * (∑ i, cOf i * uOf i) + w ^ 2 * (∑ i, (uOf i) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hc's : ∀ l : Fin (d - 1), cOf (idx.symm l).1 = p ⟨l.1, by omega⟩ := fun l => by
        dsimp only [cOf]; rw [dif_neg (idx.symm l).2]
        have he : idx ⟨(idx.symm l).1, (idx.symm l).2⟩ = l := idx.apply_symm_apply l
        congr 1; exact Fin.ext (by simp [he])
      have hu's : ∀ l : Fin (d - 1), uOf (idx.symm l).1 = p ⟨d - 1 + l.1, by omega⟩ := fun l => by
        dsimp only [uOf]; rw [dif_neg (idx.symm l).2]
        have he : idx ⟨(idx.symm l).1, (idx.symm l).2⟩ = l := idx.apply_symm_apply l
        congr 1; exact Fin.ext (by simp [he])
      have hci0 : cOf i0 = -∑ l : Fin (d - 1), p ⟨l.1, by omega⟩ * p ⟨d - 1 + l.1, by omega⟩ := by
        dsimp only [cOf]; rw [dif_pos rfl]
      have hui0 : uOf i0 = 1 := by dsimp only [uOf]; rw [dif_pos rfl]
      have horth : (∑ i : Fin d, cOf i * uOf i) = 0 := by
        rw [hsplit (fun i => cOf i * uOf i), hci0, hui0, mul_one]
        simp only [hc's, hu's, neg_add_cancel]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hexp, horth, mul_zero, add_zero, hsplit (fun i => (cOf i) ^ 2),
        hsplit (fun i => (uOf i) ^ 2), hci0, hui0, neg_sq, one_pow, hw]
      simp only [hc's, hu's, projF, phiModel]
    rw [hev.fderiv_eq]
    let pr : Fin (2 * d - 1) → CSpace (2 * d - 1) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2 * d - 1) => ℂ)
    have hc0 : ∀ l : Fin (d - 1), p_c ⟨l.1, by omega⟩ = 0 := fun l =>
      if_neg (by have := l.2; dsimp only; omega)
    have hσ0 : p_c ⟨2 * d - 2, by omega⟩ = 0 :=
      if_neg (by dsimp only; omega)
    have hu2_0 : 1 + (∑ l : Fin (d - 1), (p_c ⟨d - 1 + l.1, by omega⟩) ^ 2) = 0 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d - 1))]
      · dsimp only [p_c]; rw [if_pos (by omega), Complex.I_sq]; ring
      · intro l _ hl
        have hl0 : l.1 ≠ 0 := fun e => hl (Fin.ext e)
        dsimp only [p_c]; rw [if_neg (by omega), zero_pow two_ne_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcu : HasFDerivAt
        (fun p : CSpace (2 * d - 1) => ∑ l : Fin (d - 1),
          p ⟨l.1, by omega⟩ * p ⟨d - 1 + l.1, by omega⟩)
        (∑ l : Fin (d - 1), p_c ⟨d - 1 + l.1, by omega⟩ • pr ⟨l.1, by omega⟩) p_c :=
      HasFDerivAt.fun_sum fun l _ =>
        (((pr ⟨l.1, by omega⟩).hasFDerivAt (x := p_c)).mul
          ((pr ⟨d - 1 + l.1, by omega⟩).hasFDerivAt (x := p_c))).congr_fderiv
          (by ext v; simp [pr, hc0 l])
    have hcu_sq : HasFDerivAt
        (fun p : CSpace (2 * d - 1) => (∑ l : Fin (d - 1),
          p ⟨l.1, by omega⟩ * p ⟨d - 1 + l.1, by omega⟩) ^ 2)
        (0 : CSpace (2 * d - 1) →L[ℂ] ℂ) p_c :=
      (hcu.pow 2).congr_fderiv (by ext v; simp [hc0])
    have hc2 : HasFDerivAt
        (fun p : CSpace (2 * d - 1) => ∑ l : Fin (d - 1), (p ⟨l.1, by omega⟩) ^ 2)
        (0 : CSpace (2 * d - 1) →L[ℂ] ℂ) p_c :=
      (HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) =>
        ((pr ⟨l.1, by omega⟩).hasFDerivAt (x := p_c)).pow 2).congr_fderiv
        (by ext v; simp [pr, hc0])
    have hσu : HasFDerivAt
        (fun p : CSpace (2 * d - 1) => p ⟨2 * d - 2, by omega⟩ *
          (1 + ∑ l : Fin (d - 1), (p ⟨d - 1 + l.1, by omega⟩) ^ 2))
        (0 : CSpace (2 * d - 1) →L[ℂ] ℂ) p_c := by
      have hu2 := (HasFDerivAt.fun_sum fun (l : Fin (d - 1)) (_ : l ∈ Finset.univ) =>
        ((pr ⟨d - 1 + l.1, by omega⟩).hasFDerivAt (x := p_c)).pow 2).const_add (1 : ℂ)
      exact (((pr ⟨2 * d - 2, by omega⟩).hasFDerivAt (x := p_c)).mul hu2).congr_fderiv
        (by ext v; simp [pr, hσ0, hu2_0])
    have htot : HasFDerivAt projF (0 : CSpace (2 * d - 1) →L[ℂ] ℂ) p_c :=
      (((hcu_sq.add hc2).add hσu).congr_fderiv (by simp))
    exact htot.fderiv
  refine ⟨instTop, instChart, hT2, hManif, hUniv, hproj_mdiff, hex_crit, ?_, ?_⟩
  · intro Z hZc
    let G := (hcover Z).choose
    have hG : G ∈ 𝒢 := (hcover Z).choose_spec.1
    have hZ : Z ∈ G.pe.source := (hcover Z).choose_spec.2
    have hf0 := (hchart_crit hG hZ).mp hZc
    have hv := (G.crit_ok (G.pe Z) (G.pe.map_source hZ) hf0).1
    rwa [G.pe.left_inv hZ] at hv
  · intro Z hZc
    let G := (hcover Z).choose
    have hG : G ∈ 𝒢 := (hcover Z).choose_spec.1
    have hZ : Z ∈ G.pe.source := (hcover Z).choose_spec.2
    let e := core.openPartialHomeomorph G.pe ⟨G, hG, rfl⟩
    obtain ⟨_, he_hol, hsymm_hol⟩ := hG_oph hG
    have hf0 := (hchart_crit hG hZ).mp hZc
    obtain ⟨_, Ω₁, Ω₂, α, β, o₁, o₂, m₁, sub₁, ap, bij, mb, li, ri, da, db, hnf⟩ :=
      G.crit_ok (G.pe Z) (G.pe.map_source hZ) hf0
    let W : Set (Hilb2Rel d E π) := e.source ∩ e ⁻¹' Ω₁
    have hW : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source o₁
    let ψ : Hilb2Rel d E π → CSpace (2 * d - 1) := α ∘ e
    let ψ_inv : CSpace (2 * d - 1) → Hilb2Rel d E π := e.symm ∘ β
    refine ⟨W, Ω₂, ψ, ⟨hZ, m₁⟩, ap, ⟨hW, o₂, ?_, ?_, ψ_inv, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine ⟨fun Y hY => bij.mapsTo hY.2,
        fun Y₁ h1 Y₂ h2 he => by
          have := bij.injOn h1.2 h2.2 he
          rw [← e.left_inv h1.1, ← e.left_inv h2.1, this],
        fun w hw => ⟨ψ_inv w,
          ⟨e.mapsTo_symm (sub₁ (mb hw)),
            by change e (e.symm (β w)) ∈ Ω₁; rw [e.right_inv (sub₁ (mb hw))]; exact mb hw⟩,
          by change α (e (e.symm (β w))) = w; rw [e.right_inv (sub₁ (mb hw)), ri w hw]⟩⟩
    · exact (mdifferentiableOn_iff_differentiableOn.mpr da).comp
        (he_hol.mono inter_subset_left) fun _ hY => hY.2
    · exact fun w hw => ⟨e.mapsTo_symm (sub₁ (mb hw)), by
        change e (e.symm (β w)) ∈ Ω₁; rw [e.right_inv (sub₁ (mb hw))]; exact mb hw⟩
    · intro Y hY; change e.symm (β (α (e Y))) = Y; rw [li _ hY.2, e.left_inv hY.1]
    · intro w hw; change α (e (e.symm (β w))) = w; rw [e.right_inv (sub₁ (mb hw)), ri w hw]
    · exact hsymm_hol.comp (mdifferentiableOn_iff_differentiableOn.mpr db)
        fun _ hw => sub₁ (mb hw)
    · intro Y hY
      have := hnf (e Y) hY.2
      change hilbProj (e.symm (e Y)) = _ at this
      rwa [e.left_inv hY.1] at this

end Mathoverflow366916

theorem OMA.solution : type_of% @OMA.S_mo_366916.main :=
  Mathoverflow366916.main_theorem
