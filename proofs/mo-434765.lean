import OMAStatements.S_mo_434765
import Mathlib

namespace Mo434765Proof

open OMA.S_mo_434765 MeasureTheory Filter Set Function
open scoped Real Manifold Topology Matrix Matrix.Norms.Frobenius

/-! ### Part 1: Analytic refutation via holomorphic extension of `ĥ` to `{|Im z| < 1/2}` -/

private lemma exp_convex_bound {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (-2 * s * x) ≤ (1 - s) + s * Real.exp (-2 * x) := by
  have hconv : ConvexOn ℝ univ Real.exp := convexOn_exp
  have h := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (-2 * x)) (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  simpa [Real.exp_zero, mul_assoc, mul_comm, mul_left_comm] using h

private lemma norm_exp_strip_le {z : ℂ} (hz : |z.im| ≤ 1) (x : ℝ) :
    ‖Complex.exp ((z * Complex.I - 1) * (x : ℂ))‖ ≤
      ((1 - z.im) / 2) + ((1 + z.im) / 2) * Real.exp (-2 * x) := by
  rw [Complex.norm_exp]
  have hre : ((z * Complex.I - 1) * (x : ℂ)).re = (-z.im - 1) * x := by
    simp [Complex.mul_re, Complex.sub_re]
  rw [hre]
  have habs := abs_le.mp hz
  set s : ℝ := (1 + z.im) / 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have h1s : 1 - s = (1 - z.im) / 2 := by dsimp [s]; ring
  have h2s : (-z.im - 1) * x = -2 * s * x := by dsimp [s]; ring
  rw [h2s, ← h1s]
  exact exp_convex_bound hs0 hs1

private lemma norm_deriv_exp_strip_le {z : ℂ} (hz : |z.im| ≤ 1 / 2) (x : ℝ) :
    ‖(Complex.I * (x : ℂ)) * Complex.exp ((z * Complex.I - 1) * (x : ℂ))‖ ≤
      2 * (1 + Real.exp (-2 * x)) := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp]
  have hre : ((z * Complex.I - 1) * (x : ℂ)).re = (-z.im - 1) * x := by
    simp [Complex.mul_re, Complex.sub_re]
  rw [hre]
  have habs := abs_le.mp hz
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have hle1 : (-z.im - 1) * x ≤ -(x / 2) := by nlinarith
    have hle2 : x ≤ 2 * Real.exp (x / 2) := by
      have := Real.add_one_le_exp (x / 2); linarith
    have hpos : 0 < Real.exp (-2 * x) := Real.exp_pos _
    calc x * Real.exp ((-z.im - 1) * x)
        ≤ x * Real.exp (-(x / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle1) hx
      _ ≤ (2 * Real.exp (x / 2)) * Real.exp (-(x / 2)) :=
          mul_le_mul_of_nonneg_right hle2 (Real.exp_nonneg _)
      _ = 2 := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 2 * (1 + Real.exp (-2 * x)) := by linarith
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [abs_of_neg hx']
    set y : ℝ := -x
    have hy : 0 < y := by dsimp [y]; linarith
    have hle1 : (-z.im - 1) * x ≤ (3 / 2 : ℝ) * y := by dsimp [y]; nlinarith
    have hle2 : y ≤ 2 * Real.exp (y / 2) := by
      have := Real.add_one_le_exp (y / 2); linarith
    calc y * Real.exp ((-z.im - 1) * x)
        ≤ y * Real.exp ((3 / 2 : ℝ) * y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle1) hy.le
      _ ≤ (2 * Real.exp (y / 2)) * Real.exp ((3 / 2 : ℝ) * y) :=
          mul_le_mul_of_nonneg_right hle2 (Real.exp_nonneg _)
      _ = 2 * Real.exp (-2 * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [y]; ring
      _ ≤ 2 * (1 + Real.exp (-2 * x)) := by linarith

private lemma hasDerivAt_inner_phi {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ_K : Measure K) [IsProbabilityMeasure μ_K]
    {ψ : K → ℝ} (hψ : Continuous ψ)
    {z₀ : ℂ} (hz₀ : |z₀.im| < 1 / 2) :
    HasDerivAt
      (fun z : ℂ => ∫ k : K, Complex.exp ((z * Complex.I - 1) * (ψ k : ℂ)) ∂μ_K)
      (∫ k : K, (Complex.I * (ψ k : ℂ)) *
        Complex.exp ((z₀ * Complex.I - 1) * (ψ k : ℂ)) ∂μ_K) z₀ := by
  set ε : ℝ := 1 / 2 - |z₀.im|
  have hε : 0 < ε := sub_pos.mpr hz₀
  set bound : K → ℝ := fun k => 2 * (1 + Real.exp (-2 * ψ k))
  have hsub : ∀ z ∈ Metric.ball z₀ ε, |z.im| ≤ 1 / 2 := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
    have htri : |z.im| ≤ |z₀.im| + |z.im - z₀.im| := by
      have := abs_add_le z₀.im (z.im - z₀.im); simpa using this
    have hεdef : ε = 1 / 2 - |z₀.im| := rfl
    linarith
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun k : K => Complex.exp ((z * Complex.I - 1) * (ψ k : ℂ))) μ_K :=
    Eventually.of_forall fun z => (by fun_prop : Continuous _).aestronglyMeasurable
  have hF_int : Integrable (fun k : K => Complex.exp ((z₀ * Complex.I - 1) * (ψ k : ℂ))) μ_K :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable
      (fun k : K => (Complex.I * (ψ k : ℂ)) *
        Complex.exp ((z₀ * Complex.I - 1) * (ψ k : ℂ))) μ_K :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  have h_bound : ∀ᵐ k ∂μ_K, ∀ z ∈ Metric.ball z₀ ε,
      ‖(Complex.I * (ψ k : ℂ)) * Complex.exp ((z * Complex.I - 1) * (ψ k : ℂ))‖ ≤ bound k :=
    Eventually.of_forall fun k z hz => norm_deriv_exp_strip_le (hsub z hz) (ψ k)
  have hbound_int : Integrable bound μ_K :=
    (by fun_prop : Continuous bound).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_diff : ∀ᵐ k ∂μ_K, ∀ z ∈ Metric.ball z₀ ε,
      HasDerivAt (fun w : ℂ => Complex.exp ((w * Complex.I - 1) * (ψ k : ℂ)))
        ((Complex.I * (ψ k : ℂ)) * Complex.exp ((z * Complex.I - 1) * (ψ k : ℂ))) z := by
    refine Eventually.of_forall fun k z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => (w * Complex.I - 1) * (ψ k : ℂ))
        (Complex.I * (ψ k : ℂ)) z := by
      simpa using (((hasDerivAt_id z).mul_const Complex.I).sub_const (1 : ℂ)).mul_const (ψ k : ℂ)
    simpa [mul_comm] using h1.cexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hε) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- General refutation: for any space `G` and compact group `K`, if `ψ : G → K → ℝ` is continuous
with `∫_K exp(-2 ψ(g, k)) dμ_K = 1` for all `g`, and `h ∈ L¹(G, μ_G)` is strictly positive, then
`u ↦ ∫_G h(g) (∫_K exp((i u - 1) ψ(g, k)) dμ_K) dμ_G` cannot vanish for all large `u : ℝ`. -/
private theorem no_integrable_pos_with_vanishing_ray
    {G K : Type*} [TopologicalSpace G] [FirstCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ_G : Measure G) [NeZero μ_G] [μ_G.IsOpenPosMeasure] [Nonempty G]
    [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] (μ_K : Measure K) [IsProbabilityMeasure μ_K]
    {ψ : G × K → ℝ} (hψ : Continuous ψ)
    (hJac : ∀ g : G, ∫ k : K, Real.exp (-2 * ψ (g, k)) ∂μ_K = 1)
    {h : G → ℝ} (hh_pos : ∀ g : G, 0 < h g) (hh_int : Integrable h μ_G)
    {R : ℝ}
    (hvan : ∀ u : ℝ, R < u →
      (∫ g : G, (h g : ℂ) *
        (∫ k : K, Complex.exp (((u : ℂ) * Complex.I - 1) * (ψ (g, k) : ℂ)) ∂μ_K) ∂μ_G) = 0) :
    False := by
  let Φ : ℂ → G → ℂ := fun z g =>
    ∫ k : K, Complex.exp ((z * Complex.I - 1) * (ψ (g, k) : ℂ)) ∂μ_K
  let Φ' : ℂ → G → ℂ := fun z g =>
    ∫ k : K, (Complex.I * (ψ (g, k) : ℂ)) *
      Complex.exp ((z * Complex.I - 1) * (ψ (g, k) : ℂ)) ∂μ_K
  let F : ℂ → ℂ := fun z => ∫ g : G, (h g : ℂ) * Φ z g ∂μ_G
  have hΦ_cont : ∀ z : ℂ, Continuous (Φ z) := fun z => by
    simpa [Φ] using continuous_parametric_integral_of_continuous
      (f := fun g k => Complex.exp ((z * Complex.I - 1) * (ψ (g, k) : ℂ)))
      (s := univ) (by fun_prop) isCompact_univ
  have hΦ'_cont : ∀ z : ℂ, Continuous (Φ' z) := fun z => by
    simpa [Φ'] using continuous_parametric_integral_of_continuous
      (f := fun g k => (Complex.I * (ψ (g, k) : ℂ)) *
        Complex.exp ((z * Complex.I - 1) * (ψ (g, k) : ℂ)))
      (s := univ) (by fun_prop) isCompact_univ
  have hΦ_le : ∀ {z : ℂ}, |z.im| ≤ 1 → ∀ g : G, ‖Φ z g‖ ≤ 1 := by
    intro z hz g
    have hinte : Integrable (fun k : K => Real.exp (-2 * ψ (g, k))) μ_K :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcont1 : Integrable (fun k : K =>
        ((1 - z.im) / 2) + ((1 + z.im) / 2) * Real.exp (-2 * ψ (g, k))) μ_K :=
      (integrable_const _).add (hinte.const_mul _)
    have hcont0 : Integrable (fun k : K =>
        ‖Complex.exp ((z * Complex.I - 1) * (ψ (g, k) : ℂ))‖) μ_K :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ‖Φ z g‖
        ≤ ∫ k : K, ‖Complex.exp ((z * Complex.I - 1) * (ψ (g, k) : ℂ))‖ ∂μ_K :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ k : K, (((1 - z.im) / 2) + ((1 + z.im) / 2) * Real.exp (-2 * ψ (g, k))) ∂μ_K :=
          integral_mono hcont0 hcont1 fun k => norm_exp_strip_le hz (ψ (g, k))
      _ = ((1 - z.im) / 2) + ((1 + z.im) / 2) * ∫ k : K, Real.exp (-2 * ψ (g, k)) ∂μ_K := by
          rw [integral_add (integrable_const _) (hinte.const_mul _), integral_const_mul]
          simp
      _ = 1 := by rw [hJac g]; ring
  have hΦ'_le : ∀ {z : ℂ}, |z.im| ≤ 1 / 2 → ∀ g : G, ‖Φ' z g‖ ≤ 4 := by
    intro z hz g
    have hint0 : Integrable (fun k : K =>
        ‖(Complex.I * (ψ (g, k) : ℂ)) *
          Complex.exp ((z * Complex.I - 1) * (ψ (g, k) : ℂ))‖) μ_K :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hinte : Integrable (fun k : K => Real.exp (-2 * ψ (g, k))) μ_K :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ‖Φ' z g‖
        ≤ ∫ k : K, ‖(Complex.I * (ψ (g, k) : ℂ)) *
            Complex.exp ((z * Complex.I - 1) * (ψ (g, k) : ℂ))‖ ∂μ_K :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ k : K, 2 * (1 + Real.exp (-2 * ψ (g, k))) ∂μ_K :=
          integral_mono hint0 ((integrable_const (1 : ℝ)).add hinte |>.const_mul 2)
            fun k => norm_deriv_exp_strip_le hz (ψ (g, k))
      _ = 2 * (1 + ∫ k : K, Real.exp (-2 * ψ (g, k)) ∂μ_K) := by
          rw [integral_const_mul, integral_add (integrable_const _) hinte]; simp
      _ = 4 := by rw [hJac g]; norm_num
  set U : Set ℂ := {z : ℂ | |z.im| < 1 / 2}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change |z₁.im| < 1 / 2 at hz₁
      change |z₂.im| < 1 / 2 at hz₂
      change |(a • z₁ + b • z₂).im| < 1 / 2
      have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp
      rw [him]
      calc |a * z₁.im + b * z₂.im|
          ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
        _ = a * |z₁.im| + b * |z₂.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (1 / 2) + b * (1 / 2) := by
            rcases ha.eq_or_lt with rfl | ha'
            · have hb1 : b = 1 := by linarith
              subst hb1; linarith
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ ha')
                (mul_le_mul_of_nonneg_left hz₂.le hb)
        _ = 1 / 2 := by linarith
    exact hconv.isPreconnected
  have hDiff : DifferentiableOn ℂ F U := by
    intro z₀ hz₀
    change |z₀.im| < 1 / 2 at hz₀
    set δ : ℝ := 1 / 2 - |z₀.im|
    have hδ : 0 < δ := sub_pos.mpr hz₀
    have hsub : ∀ z ∈ Metric.ball z₀ δ, |z.im| < 1 / 2 := by
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
      have htri : |z.im| ≤ |z₀.im| + |z.im - z₀.im| := by
        have := abs_add_le z₀.im (z.im - z₀.im); simpa using this
      have hδdef : δ = 1 / 2 - |z₀.im| := rfl
      linarith
    have hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun g : G => (h g : ℂ) * Φ z g) μ_G :=
      Eventually.of_forall fun z =>
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_int.aestronglyMeasurable).mul
          (hΦ_cont z).aestronglyMeasurable
    have hint : Integrable (fun g : G => (h g : ℂ) * Φ z₀ g) μ_G := by
      refine hh_int.norm.mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hh_int.aestronglyMeasurable).mul
          (hΦ_cont z₀).aestronglyMeasurable) (Eventually.of_forall fun g => ?_)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_right (norm_nonneg _) (hΦ_le (by linarith) g)
    have hmeas' : AEStronglyMeasurable (fun g : G => (h g : ℂ) * Φ' z₀ g) μ_G :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_int.aestronglyMeasurable).mul
        (hΦ'_cont z₀).aestronglyMeasurable
    have hbd : ∀ᵐ g ∂μ_G, ∀ z ∈ Metric.ball z₀ δ,
        ‖(h g : ℂ) * Φ' z g‖ ≤ 4 * ‖h g‖ := by
      refine Eventually.of_forall fun g z hz => ?_
      rw [norm_mul, Complex.norm_real, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (hΦ'_le (hsub z hz).le g) (norm_nonneg _)
    have hbd_int : Integrable (fun g : G => 4 * ‖h g‖) μ_G := hh_int.norm.const_mul 4
    have hder : ∀ᵐ g ∂μ_G, ∀ z ∈ Metric.ball z₀ δ,
        HasDerivAt (fun w : ℂ => (h g : ℂ) * Φ w g) ((h g : ℂ) * Φ' z g) z :=
      Eventually.of_forall fun g z hz =>
        (hasDerivAt_inner_phi μ_K (hψ.comp (Continuous.prodMk_right g)) (hsub z hz)).const_mul _
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hδ) hmeas hint hmeas' hbd hbd_int hder).2.differentiableAt.differentiableWithinAt
  have hAnal : AnalyticOnNhd ℂ F U := hDiff.analyticOnNhd hU_open
  set u₁ : ℝ := max R 0 + 1
  have hu₁ : (u₁ : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ z in 𝓝[≠] (u₁ : ℂ), F z = 0 := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    rcases hS with ⟨V, hVopen, huV, hVS⟩
    rcases Metric.isOpen_iff.mp hVopen (u₁ : ℂ) huV with ⟨η, hη, hball⟩
    set w : ℂ := ((u₁ + η / 2 : ℝ) : ℂ)
    refine ⟨w, hVS ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have : u₁ + η / 2 - u₁ = η / 2 := by ring
      rw [this, abs_of_pos (half_pos hη)]; linarith
    · intro heq
      have := congrArg Complex.re heq
      simp [w] at this; linarith
    · exact hvan (u₁ + η / 2) (by have := le_max_left R 0; linarith)
  have hF0 : F 0 = 0 :=
    hAnal.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn hu₁ hfreq (by simp [U])
  let φ₀ : G → ℝ := fun g => ∫ k : K, Real.exp (-ψ (g, k)) ∂μ_K
  have hΦ0 : ∀ g : G, Φ 0 g = (φ₀ g : ℂ) := by
    intro g
    simp only [Φ, φ₀, zero_mul, zero_sub, neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact integral_ofReal
  have hφ₀_pos : ∀ g : G, 0 < φ₀ g := by
    intro g
    have hcont : Continuous (fun k : K => Real.exp (-ψ (g, k))) := by fun_prop
    rcases isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn with ⟨k₀, -, hk₀⟩
    have hmin : 0 < Real.exp (-ψ (g, k₀)) := Real.exp_pos _
    calc 0 < Real.exp (-ψ (g, k₀)) := hmin
      _ = ∫ _ : K, Real.exp (-ψ (g, k₀)) ∂μ_K := by simp
      _ ≤ φ₀ g := integral_mono (integrable_const _)
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun k => hk₀ (mem_univ k)
  have hφ₀_int : Integrable (fun g : G => h g * φ₀ g) μ_G := by
    have hF0_int : Integrable (fun g : G => (h g : ℂ) * Φ 0 g) μ_G := by
      refine hh_int.norm.mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hh_int.aestronglyMeasurable).mul
          (hΦ_cont 0).aestronglyMeasurable) (Eventually.of_forall fun g => ?_)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_right (norm_nonneg _) (hΦ_le (by simp) g)
    have hre := hF0_int.re
    convert hre using 1; ext g
    simp [hΦ0 g, ← Complex.ofReal_mul]
  have hint_zero : ∫ g : G, h g * φ₀ g ∂μ_G = 0 := by
    have : F 0 = ((∫ g : G, h g * φ₀ g ∂μ_G : ℝ) : ℂ) := by
      simp_rw [F, hΦ0, ← Complex.ofReal_mul]
      exact integral_ofReal
    exact Complex.ofReal_eq_zero.mp (this.symm.trans hF0)
  have hae : (fun g : G => h g * φ₀ g) =ᵐ[μ_G] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun g => mul_nonneg (hh_pos g).le (hφ₀_pos g).le) hφ₀_int).mp hint_zero
  have hne : ∀ g : G, h g * φ₀ g ≠ 0 := fun g => ne_of_gt (mul_pos (hh_pos g) (hφ₀_pos g))
  have hempty : μ_G univ = 0 := by
    refine measure_mono_null (fun g _ => hne g) ?_
    exact ae_iff.mp hae
  exact (IsOpen.measure_pos μ_G isOpen_univ univ_nonempty).ne' hempty

/-! ### Part 2: Complete `SL₂(ℝ)` witness with left-invariant proper metric, smooth Lie group
structure, Iwasawa decomposition `SL₂(ℝ) = SO(2) · A · N`, and Jacobian identity -/

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private structure SL2 where
  mat : M2
  det_eq : mat.det = 1

private lemma SL2.ext {g₁ g₂ : SL2} (h : g₁.mat = g₂.mat) : g₁ = g₂ := by
  cases g₁; cases g₂; simp only [mk.injEq]; exact h

private def adjM2 (A : M2) : M2 := !![A 1 1, -A 0 1; -A 1 0, A 0 0]

private lemma mul_adjM2 (A : M2) (hA : A.det = 1) : A * adjM2 A = 1 := by
  rw [Matrix.det_fin_two] at hA
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjM2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma adjM2_mul (A : M2) (hA : A.det = 1) : adjM2 A * A = 1 := by
  rw [Matrix.det_fin_two] at hA
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjM2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private instance : Group SL2 where
  one := ⟨1, Matrix.det_one⟩
  mul g₁ g₂ := ⟨g₁.mat * g₂.mat, by rw [Matrix.det_mul, g₁.det_eq, g₂.det_eq, one_mul]⟩
  inv g := ⟨adjM2 g.mat, by
    have := g.det_eq; rw [Matrix.det_fin_two] at this ⊢; simp [adjM2]; linarith⟩
  one_mul g := SL2.ext (one_mul g.mat)
  mul_one g := SL2.ext (mul_one g.mat)
  mul_assoc a b c := SL2.ext (mul_assoc a.mat b.mat c.mat)
  inv_mul_cancel g := SL2.ext (adjM2_mul g.mat g.det_eq)

@[simp] private lemma SL2.one_mat : (1 : SL2).mat = 1 := rfl
@[simp] private lemma SL2.mul_mat (a b : SL2) : (a * b).mat = a.mat * b.mat := rfl
@[simp] private lemma SL2.inv_mat (a : SL2) : a⁻¹.mat = adjM2 a.mat := rfl

private noncomputable def frobSq (A : M2) : ℝ :=
  A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

private noncomputable def frob (A : M2) : ℝ := Real.sqrt (frobSq A)

private lemma frobSq_nonneg (A : M2) : 0 ≤ frobSq A := by dsimp [frobSq]; positivity
private lemma frob_nonneg (A : M2) : 0 ≤ frob A := Real.sqrt_nonneg _

@[simp] private lemma frob_zero : frob 0 = 0 := by simp [frob, frobSq]

private lemma frob_eq_zero {A : M2} (h : frob A = 0) : A = 0 := by
  have hsq : frobSq A = 0 := (Real.sqrt_eq_zero (frobSq_nonneg A)).mp h
  dsimp [frobSq] at hsq
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> nlinarith [sq_nonneg (A 0 0),
    sq_nonneg (A 0 1), sq_nonneg (A 1 0), sq_nonneg (A 1 1)]

private lemma frob_add_le (A B : M2) : frob (A + B) ≤ frob A + frob B := by
  rw [← Real.sqrt_sq (add_nonneg (frob_nonneg A) (frob_nonneg B))]
  refine Real.sqrt_le_sqrt ?_
  have hcs : (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) ^ 2 ≤
      frobSq A * frobSq B := by
    dsimp [frobSq]
    nlinarith [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0),
      sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0),
      sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0),
      sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1),
      sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1),
      sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]
  have hcs' : A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 ≤
      frob A * frob B := by
    have := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (frobSq_nonneg A)] at this
    exact (le_abs_self _).trans this
  have hsqA : frob A ^ 2 = frobSq A := Real.sq_sqrt (frobSq_nonneg A)
  have hsqB : frob B ^ 2 = frobSq B := Real.sq_sqrt (frobSq_nonneg B)
  have hexp : frobSq (A + B) = frobSq A + frobSq B +
      2 * (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) := by
    simp only [frobSq, Matrix.add_apply]; ring
  nlinarith

private lemma frob_mul_le (A B : M2) : frob (A * B) ≤ frob A * frob B := by
  unfold frob
  rw [← Real.sqrt_mul (frobSq_nonneg A)]
  refine Real.sqrt_le_sqrt ?_
  simp only [frobSq, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0),
    sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
    sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0),
    sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1)]

private noncomputable def psiSL (g : SL2) : ℝ := Real.log (1 + frob (g.mat - 1))

private lemma psiSL_nonneg (g : SL2) : 0 ≤ psiSL g :=
  Real.log_nonneg (by linarith [frob_nonneg (g.mat - 1)])

@[simp] private lemma psiSL_one : psiSL 1 = 0 := by simp [psiSL]

private lemma psiSL_mul_le (a b : SL2) : psiSL (a * b) ≤ psiSL a + psiSL b := by
  dsimp [psiSL]
  have ha : 0 < 1 + frob (a.mat - 1) := by linarith [frob_nonneg (a.mat - 1)]
  have hb : 0 < 1 + frob (b.mat - 1) := by linarith [frob_nonneg (b.mat - 1)]
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (by linarith [frob_nonneg (a.mat * b.mat - 1)]) ?_
  have hid : a.mat * b.mat - 1 = (a.mat - 1) * (b.mat - 1) + ((a.mat - 1) + (b.mat - 1)) := by
    noncomm_ring
  rw [hid]
  have h1 := frob_add_le ((a.mat - 1) * (b.mat - 1)) ((a.mat - 1) + (b.mat - 1))
  have h2 := frob_mul_le (a.mat - 1) (b.mat - 1)
  have h3 := frob_add_le (a.mat - 1) (b.mat - 1)
  linarith

private noncomputable instance : MetricSpace SL2 where
  dist a b := psiSL (a⁻¹ * b) + psiSL (b⁻¹ * a)
  dist_self a := by simp
  dist_comm a b := add_comm _ _
  dist_triangle a b c := by
    have h1 : psiSL (a⁻¹ * c) ≤ psiSL (a⁻¹ * b) + psiSL (b⁻¹ * c) := by
      have heq : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
      rw [heq]; exact psiSL_mul_le _ _
    have h2 : psiSL (c⁻¹ * a) ≤ psiSL (c⁻¹ * b) + psiSL (b⁻¹ * a) := by
      have heq : c⁻¹ * a = (c⁻¹ * b) * (b⁻¹ * a) := by group
      rw [heq]; exact psiSL_mul_le _ _
    linarith
  eq_of_dist_eq_zero {a b} h := by
    have h0 : psiSL (a⁻¹ * b) = 0 :=
      le_antisymm (by linarith [psiSL_nonneg (b⁻¹ * a)]) (psiSL_nonneg _)
    have hlog : 1 + frob ((a⁻¹ * b).mat - 1) = 1 := by
      have := congrArg Real.exp h0
      rwa [psiSL, Real.exp_log (by linarith [frob_nonneg ((a⁻¹ * b).mat - 1)]),
        Real.exp_zero] at this
    have hsub : (a⁻¹ * b).mat = 1 := sub_eq_zero.mp (frob_eq_zero (by linarith))
    exact inv_mul_eq_one.mp (SL2.ext hsub)

private lemma dist_SL2_def (a b : SL2) : dist a b = psiSL (a⁻¹ * b) + psiSL (b⁻¹ * a) := rfl

private lemma dist_SL2_left_inv (x y z : SL2) : dist (x * y) (x * z) = dist y z := by
  simp only [dist_SL2_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

private lemma continuous_frob : Continuous frob := by
  unfold frob frobSq; fun_prop

private lemma continuous_adjM2 : Continuous adjM2 :=
  continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> dsimp [adjM2] <;> fun_prop

private lemma frob_eq_norm (A : M2) : ‖A‖ = frob A := by
  rw [Matrix.frobenius_norm_def, frob, frobSq, Real.sqrt_eq_rpow]
  simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs]
  congr 1
  rw [Real.rpow_two, Real.rpow_two, Real.rpow_two, Real.rpow_two,
    sq_abs, sq_abs, sq_abs, sq_abs]
  ring

private lemma isInducing_mat : Topology.IsInducing (SL2.mat : SL2 → M2) := by
  rw [Topology.isInducing_iff_nhds]
  intro a
  refine le_antisymm ?_ ?_
  · rw [← tendsto_iff_comap]
    refine Metric.tendsto_nhds_nhds.mpr fun δ hδ => ?_
    set η : ℝ := δ / (‖a.mat‖ + 1)
    have hη : 0 < η := div_pos hδ (by linarith [norm_nonneg a.mat])
    refine ⟨Real.log (1 + η), Real.log_pos (by linarith), fun {b} hb => ?_⟩
    rw [dist_SL2_def] at hb
    have h1 : Real.log (1 + frob ((a⁻¹ * b).mat - 1)) < Real.log (1 + η) :=
      lt_of_le_of_lt (by linarith [psiSL_nonneg (b⁻¹ * a)] : psiSL (a⁻¹ * b) ≤ _) hb
    have h2 : ‖(a⁻¹ * b).mat - 1‖ < η := by
      rw [frob_eq_norm]
      have := (Real.log_lt_log_iff (by linarith [frob_nonneg ((a⁻¹ * b).mat - 1)])
        (by linarith)).mp h1
      linarith
    rw [dist_eq_norm]
    have hdiff : b.mat - a.mat = a.mat * ((a⁻¹ * b).mat - 1) := by
      simp [mul_sub, ← mul_assoc, mul_adjM2 a.mat a.det_eq]
    rw [hdiff]
    have hden : 0 < ‖a.mat‖ + 1 := by linarith [norm_nonneg a.mat]
    calc ‖a.mat * ((a⁻¹ * b).mat - 1)‖
        ≤ ‖a.mat‖ * ‖(a⁻¹ * b).mat - 1‖ := norm_mul_le _ _
      _ ≤ (‖a.mat‖ + 1) * ‖(a⁻¹ * b).mat - 1‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖a.mat‖ + 1) * η := mul_lt_mul_of_pos_left h2 hden
      _ = δ := mul_div_cancel₀ δ hden.ne'
  · intro S hS
    rcases Metric.mem_nhds_iff.mp hS with ⟨ε, hε, hsub⟩
    let F : M2 → ℝ := fun B =>
      Real.log (1 + frob (adjM2 a.mat * B - 1)) + Real.log (1 + frob (adjM2 B * a.mat - 1))
    have hcont : Continuous F := by
      have hc1 : Continuous (fun B : M2 => 1 + frob (adjM2 a.mat * B - 1)) :=
        continuous_const.add (continuous_frob.comp
          ((continuous_const.mul continuous_id).sub continuous_const))
      have hc2 : Continuous (fun B : M2 => 1 + frob (adjM2 B * a.mat - 1)) :=
        continuous_const.add (continuous_frob.comp
          ((continuous_adjM2.mul continuous_const).sub continuous_const))
      exact (hc1.log fun B => ne_of_gt (by linarith [frob_nonneg (adjM2 a.mat * B - 1)])).add
        (hc2.log fun B => ne_of_gt (by linarith [frob_nonneg (adjM2 B * a.mat - 1)]))
    have hval : F a.mat = 0 := by simp [F, adjM2_mul a.mat a.det_eq]
    have hopen : F ⁻¹' Iio ε ∈ 𝓝 a.mat :=
      hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith))
    refine ⟨F ⁻¹' Iio ε, hopen, fun b hb => hsub ?_⟩
    have hb' : F b.mat < ε := hb
    rw [Metric.mem_ball, dist_SL2_def, add_comm]
    exact hb'

private lemma isClosedEmbedding_mat : Topology.IsClosedEmbedding (SL2.mat : SL2 → M2) where
  toIsInducing := isInducing_mat
  injective _ _ := SL2.ext
  isClosed_range := by
    have hrange : range SL2.mat = {A : M2 | A.det = 1} := by
      ext A; exact ⟨by rintro ⟨g, rfl⟩; exact g.det_eq, fun h => ⟨⟨A, h⟩, rfl⟩⟩
    rw [hrange]
    exact isClosed_eq (by fun_prop) continuous_const

private lemma continuous_mat : Continuous (SL2.mat : SL2 → M2) := isInducing_mat.continuous

private lemma continuous_mat_entry (i j : Fin 2) : Continuous (fun g : SL2 => g.mat i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_mat)

private instance : IsTopologicalGroup SL2 where
  continuous_mul := by
    rw [isInducing_mat.continuous_iff]
    exact (continuous_mat.comp continuous_fst).mul (continuous_mat.comp continuous_snd)
  continuous_inv := by
    rw [isInducing_mat.continuous_iff]
    exact continuous_adjM2.comp continuous_mat

private instance : ProperSpace SL2 where
  isCompact_closedBall x r := by
    have himg : IsCompact (SL2.mat '' Metric.closedBall x r) := by
      have hclosed : IsClosed (SL2.mat '' Metric.closedBall x r) :=
        isClosedEmbedding_mat.isClosedMap _ Metric.isClosed_closedBall
      refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
      rw [isBounded_iff_forall_norm_le]
      set M : ℝ := (frob x.mat + 1) * (Real.exp (max r 0) + 2)
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      rw [Metric.mem_closedBall, dist_comm, dist_SL2_def] at hg
      have h1 : Real.log (1 + frob ((x⁻¹ * g).mat - 1)) ≤ max r 0 := by
        have hle : psiSL (x⁻¹ * g) ≤ r := by linarith [psiSL_nonneg (g⁻¹ * x)]
        exact hle.trans (le_max_left r 0)
      have h2 : 1 + frob ((x⁻¹ * g).mat - 1) ≤ Real.exp (max r 0) := by
        have hpos : 0 < 1 + frob ((x⁻¹ * g).mat - 1) := by
          linarith [frob_nonneg ((x⁻¹ * g).mat - 1)]
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr h1
      have h3 : frob (x⁻¹ * g).mat ≤ Real.exp (max r 0) + 2 := by
        have heq : (x⁻¹ * g).mat = ((x⁻¹ * g).mat - 1) + 1 := by simp
        have hf1 : frob 1 ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          refine Real.sqrt_le_sqrt ?_; norm_num [frobSq]
        have := frob_add_le ((x⁻¹ * g).mat - 1) 1
        rw [← heq] at this; linarith
      have h4 : frob g.mat ≤ M := by
        have heq : g.mat = x.mat * (x⁻¹ * g).mat := by
          simp [← mul_assoc, mul_adjM2 x.mat x.det_eq]
        rw [heq]
        exact (frob_mul_le _ _).trans
          (mul_le_mul (by linarith) h3 (frob_nonneg _) (by linarith [frob_nonneg x.mat]))
      rw [frob_eq_norm]; linarith [frob_nonneg g.mat]
    have hpre : IsCompact (SL2.mat ⁻¹' (SL2.mat '' Metric.closedBall x r)) :=
      isClosedEmbedding_mat.isCompact_preimage himg
    rwa [preimage_image_eq _ isClosedEmbedding_mat.injective] at hpre

private noncomputable def rotSL (θ : ℝ) : SL2 :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    simp [Matrix.det_fin_two]; linarith [Real.sin_sq_add_cos_sq θ]⟩

private noncomputable def diagSL (t : ℝ) : SL2 :=
  ⟨!![Real.exp t, 0; 0, Real.exp (-t)], by simp [Matrix.det_fin_two, ← Real.exp_add]⟩

private def unipSL (x : ℝ) : SL2 :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma rotSL_add (α β : ℝ) : rotSL (α + β) = rotSL α * rotSL β := by
  apply SL2.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotSL, Real.cos_add, Real.sin_add] <;> ring

private instance : NoncompactSpace SL2 := by
  refine ⟨fun hcomp => ?_⟩
  have hcp : IsCompact (univ : Set SL2) := hcomp
  rcases hcp.exists_bound_of_continuousOn (continuous_mat_entry 0 0).continuousOn with ⟨C, hC⟩
  set t : ℝ := max C 0 + 1
  have h1 := hC (diagSL t) (mem_univ _)
  simp only [diagSL, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), Matrix.of_apply,
    Matrix.cons_val_zero] at h1
  linarith [Real.add_one_le_exp t, le_max_left C 0]

private instance : Finite (Subgroup.center SL2) := by
  let negOne : SL2 := ⟨-1, by simp [Matrix.det_fin_two]⟩
  have hsub : (Subgroup.center SL2 : Set SL2) ⊆ ({1, negOne} : Set SL2) := by
    intro z hz
    have hz' : ∀ g : SL2, g * z = z * g := Subgroup.mem_center_iff.mp hz
    have h1 := congrArg SL2.mat (hz' (unipSL 1))
    have h2 := congrArg SL2.mat (hz' ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩)
    have hc : z.mat 1 0 = 0 := by
      have := congrFun (congrFun h1 1) 1
      simp [unipSL, Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
    have had : z.mat 0 0 = z.mat 1 1 := by
      have := congrFun (congrFun h1 0) 1
      simp [unipSL, Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
    have hb : z.mat 0 1 = 0 := by
      have := congrFun (congrFun h2 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
    have hdet := z.det_eq
    rw [Matrix.det_fin_two, ← had, hb, hc] at hdet
    have hsq : z.mat 0 0 = 1 ∨ z.mat 0 0 = -1 := sq_eq_one_iff.mp (by nlinarith)
    rcases hsq with ha | ha
    · left; apply SL2.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [← had, ha, hb, hc]
    · right; apply SL2.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [negOne, ← had, ha, hb, hc]
  exact Finite.Set.subset _ hsub

private lemma colNormSq_pos (g : SL2) : 0 < g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2 := by
  by_contra h
  have ha : g.mat 0 0 = 0 := by nlinarith [sq_nonneg (g.mat 0 0), sq_nonneg (g.mat 1 0)]
  have hc : g.mat 1 0 = 0 := by nlinarith [sq_nonneg (g.mat 0 0), sq_nonneg (g.mat 1 0)]
  have hdet := g.det_eq
  rw [Matrix.det_fin_two, ha, hc] at hdet; norm_num at hdet

private noncomputable def iwT (g : SL2) : ℝ :=
  (1 / 2 : ℝ) * Real.log (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2)

private noncomputable def iwX (g : SL2) : ℝ :=
  (g.mat 0 0 * g.mat 0 1 + g.mat 1 0 * g.mat 1 1) / (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2)

private noncomputable def iwK (g : SL2) : SL2 :=
  let r := Real.sqrt (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2)
  ⟨!![g.mat 0 0 / r, -g.mat 1 0 / r; g.mat 1 0 / r, g.mat 0 0 / r], by
    have hpos := colNormSq_pos g
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : r ^ 2 = g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2 := Real.sq_sqrt hpos.le
    rw [Matrix.det_fin_two]; simp; field_simp; linarith⟩

private lemma exp_iwT (g : SL2) :
    Real.exp (iwT g) = Real.sqrt (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2) := by
  rw [iwT, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (colNormSq_pos g)]; ring_nf

private lemma exp_neg_iwT (g : SL2) :
    Real.exp (-iwT g) = (Real.sqrt (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2))⁻¹ := by
  rw [Real.exp_neg, exp_iwT]

private lemma iwasawa_mul_eq (g : SL2) :
    iwK g * diagSL (iwT g) * unipSL (iwX g) = g := by
  have hpos := colNormSq_pos g
  set s := g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2
  set r := Real.sqrt s
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs : s ≠ 0 := hpos.ne'
  have hsq : r ^ 2 = s := Real.sq_sqrt hpos.le
  have hdet := g.det_eq; rw [Matrix.det_fin_two] at hdet
  have ha := g.mat 0 0; have hb := g.mat 0 1; have hc := g.mat 1 0; have hd := g.mat 1 1
  apply SL2.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [SL2.mul_mat, iwK, diagSL, unipSL, iwX, exp_iwT, exp_neg_iwT,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero, zero_add, mul_one]
  · change g.mat 0 0 / r * r = g.mat 0 0; field_simp
  · change g.mat 0 0 / r * r * ((g.mat 0 0 * g.mat 0 1 + g.mat 1 0 * g.mat 1 1) / s) +
        -g.mat 1 0 / r * r⁻¹ = g.mat 0 1
    field_simp; rw [hsq]; dsimp [s]
    linear_combination g.mat 1 0 * (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2) * hdet
  · change g.mat 1 0 / r * r = g.mat 1 0; field_simp
  · change g.mat 1 0 / r * r * ((g.mat 0 0 * g.mat 0 1 + g.mat 1 0 * g.mat 1 1) / s) +
        g.mat 0 0 / r * r⁻¹ = g.mat 1 1
    field_simp; rw [hsq]; dsimp [s]
    linear_combination -g.mat 0 0 * (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2) * hdet

private noncomputable def iwMap (v : E3) : SL2 :=
  rotSL (v 0) * diagSL (v 1) * unipSL (v 2)

private lemma contDiff_entry (i j : Fin 2) : ContDiff ℝ ⊤ (fun A : M2 => A i j) := by
  let L : M2 →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

private lemma contDiff_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → M2} (h : ∀ i j : Fin 2, ContDiff ℝ ⊤ (fun x => f x i j)) : ContDiff ℝ ⊤ f := by
  let mkM : (Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] M2 :=
    { toFun := fun p => Matrix.of p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hpi : ContDiff ℝ ⊤ (fun x : E => fun i j : Fin 2 => f x i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => h i j
  exact mkM.toContinuousLinearMap.contDiff.comp hpi

private lemma contDiff_iwMap_mat : ContDiff ℝ ⊤ (fun v : E3 => (iwMap v).mat) := by
  refine contDiff_of_entries fun i j => ?_
  have h0 : ContDiff ℝ ⊤ (fun v : E3 => v 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ⊤ (fun v : E3 => v 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ⊤ (fun v : E3 => v 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  fin_cases i <;> fin_cases j <;>
    simp only [iwMap, SL2.mul_mat, rotSL, diagSL, unipSL, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    fun_prop

private lemma continuous_iwMap : Continuous iwMap := by
  rw [isInducing_mat.continuous_iff]; exact contDiff_iwMap_mat.continuous

private instance : Nonempty SL2 := ⟨1⟩

private instance : ConnectedSpace SL2 where
  toNonempty := inferInstance
  isPreconnected_univ := by
    have hsurj : Surjective iwMap := by
      intro g
      set z : ℂ := ⟨g.mat 0 0, g.mat 1 0⟩
      have hz : z ≠ 0 := by
        intro h0
        have ha : g.mat 0 0 = 0 := congrArg Complex.re h0
        have hc : g.mat 1 0 = 0 := congrArg Complex.im h0
        have := colNormSq_pos g; rw [ha, hc] at this; norm_num at this
      refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Complex.arg z, iwT g, iwX g], ?_⟩
      have hnorm : ‖z‖ = Real.sqrt (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2) := by
        simp [Complex.norm_def, Complex.normSq_apply, z, sq]
      have hrot : rotSL (Complex.arg z) = iwK g := by
        apply SL2.ext; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [rotSL, iwK, Complex.cos_arg hz, Complex.sin_arg, hnorm, z, neg_div]
      change rotSL (Complex.arg z) * diagSL (iwT g) * unipSL (iwX g) = g
      rw [hrot]; exact iwasawa_mul_eq g
    rw [← hsurj.range_eq]
    exact isPreconnected_range continuous_iwMap

/-! #### Two-chart smooth Lie group structure on `SL₂(ℝ)` -/

private noncomputable def chartPosMat (A : M2) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Complex.arg ⟨A 0 0, A 1 0⟩,
      (1 / 2 : ℝ) * Real.log (A 0 0 ^ 2 + A 1 0 ^ 2),
      (A 0 0 * A 0 1 + A 1 0 * A 1 1) / (A 0 0 ^ 2 + A 1 0 ^ 2)]

private lemma contDiffAt_chartPosMat {A : M2}
    (hA : (⟨A 0 0, A 1 0⟩ : ℂ) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ⊤ chartPosMat A := by
  have hpos : 0 < A 0 0 ^ 2 + A 1 0 ^ 2 := by
    rcases Complex.mem_slitPlane_iff.mp hA with h1 | h2
    · dsimp at h1; positivity
    · dsimp at h2; have : 0 < A 1 0 ^ 2 := sq_pos_of_ne_zero h2; positivity
  have he : ContDiff ℝ ⊤ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm : (Fin 3 → ℝ) → E3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  refine he.contDiffAt.comp A (contDiffAt_pi.mpr fun i => ?_)
  have hc (p q : Fin 2) : ContDiffAt ℝ ⊤ (fun B : M2 => B p q) A :=
    (contDiff_entry p q).contDiffAt
  fin_cases i
  · have hz : ContDiffAt ℝ ⊤ (fun B : M2 => (B 0 0 : ℂ) + (B 1 0 : ℂ) * Complex.I) A := by
      have hre : ContDiff ℝ ⊤ (Complex.ofRealCLM : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      exact (hre.contDiffAt.comp A (hc 0 0)).add
        ((hre.contDiffAt.comp A (hc 1 0)).mul contDiffAt_const)
    have hA' : (A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I ∈ Complex.slitPlane := by
      convert hA using 1; exact Complex.ext (by simp) (by simp)
    have hlogC : ContDiffOn ℂ ⊤ Complex.log Complex.slitPlane :=
      DifferentiableOn.contDiffOn
        (fun w hw => (Complex.differentiableAt_log hw).differentiableWithinAt)
        Complex.isOpen_slitPlane
    have hlog : ContDiffAt ℝ ⊤ Complex.log ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) :=
      (hlogC.contDiffAt (Complex.isOpen_slitPlane.mem_nhds hA')).restrict_scalars ℝ
    have harg_diff : ContDiffAt ℝ ⊤ Complex.arg ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) :=
      (Complex.imCLM.contDiff.contDiffAt.comp _ hlog).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (Complex.log_im z).symm)
    have hcomp := harg_diff.comp A hz
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun B => ?_)
    change Complex.arg ⟨B 0 0, B 1 0⟩ = Complex.arg ((B 0 0 : ℂ) + (B 1 0 : ℂ) * Complex.I)
    congr 1; exact Complex.ext (by simp) (by simp)
  · change ContDiffAt ℝ ⊤ (fun B : M2 => (1 / 2 : ℝ) * Real.log (B 0 0 ^ 2 + B 1 0 ^ 2)) A
    have hlogR : ContDiffAt ℝ ⊤ Real.log (A 0 0 ^ 2 + A 1 0 ^ 2) :=
      Real.contDiffAt_log.mpr hpos.ne'
    have hpoly : ContDiffAt ℝ ⊤ (fun B : M2 => B 0 0 ^ 2 + B 1 0 ^ 2) A :=
      ((hc 0 0).pow 2).add ((hc 1 0).pow 2)
    exact contDiffAt_const.mul (ContDiffAt.comp (g := Real.log) A hlogR hpoly)
  · change ContDiffAt ℝ ⊤
      (fun B : M2 => (B 0 0 * B 0 1 + B 1 0 * B 1 1) / (B 0 0 ^ 2 + B 1 0 ^ 2)) A
    exact (((hc 0 0).mul (hc 0 1)).add ((hc 1 0).mul (hc 1 1))).div
      (((hc 0 0).pow 2).add ((hc 1 0).pow 2)) hpos.ne'

private def Upos : Set SL2 := {g : SL2 | (⟨g.mat 0 0, g.mat 1 0⟩ : ℂ) ∈ Complex.slitPlane}
private def Vchart : Set E3 := {v : E3 | v 0 ∈ Ioo (-Real.pi) Real.pi}

private lemma isOpen_Upos : IsOpen Upos := by
  have hc : Continuous (fun g : SL2 => (⟨g.mat 0 0, g.mat 1 0⟩ : ℂ)) := by
    have : (fun g : SL2 => (⟨g.mat 0 0, g.mat 1 0⟩ : ℂ)) =
        fun g => (g.mat 0 0 : ℂ) + (g.mat 1 0 : ℂ) * Complex.I := by
      ext g; exact Complex.ext (by simp) (by simp)
    rw [this]
    have h00 := continuous_mat_entry 0 0
    have h10 := continuous_mat_entry 1 0
    fun_prop
  exact Complex.isOpen_slitPlane.preimage hc

private lemma isOpen_Vchart : IsOpen Vchart :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous

private lemma chartPos_left_inv {g : SL2} (hg : g ∈ Upos) :
    iwMap (chartPosMat g.mat) = g := by
  set z : ℂ := ⟨g.mat 0 0, g.mat 1 0⟩
  have hz : z ≠ 0 := Complex.slitPlane_ne_zero hg
  have hnorm : ‖z‖ = Real.sqrt (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2) := by
    simp [Complex.norm_def, Complex.normSq_apply, z, sq]
  have hrot : rotSL (Complex.arg z) = iwK g := by
    apply SL2.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotSL, iwK, Complex.cos_arg hz, Complex.sin_arg, hnorm, z, neg_div]
  change rotSL (Complex.arg z) * diagSL (iwT g) * unipSL (iwX g) = g
  rw [hrot]; exact iwasawa_mul_eq g

private lemma iwMap_mem_Upos {v : E3} (hv : v ∈ Vchart) : iwMap v ∈ Upos := by
  change (⟨(iwMap v).mat 0 0, (iwMap v).mat 1 0⟩ : ℂ) ∈ Complex.slitPlane
  have h00 : (iwMap v).mat 0 0 = Real.exp (v 1) * Real.cos (v 0) := by
    simp [iwMap, rotSL, diagSL, unipSL]; ring
  have h10 : (iwMap v).mat 1 0 = Real.exp (v 1) * Real.sin (v 0) := by
    simp [iwMap, rotSL, diagSL, unipSL]; ring
  rw [h00, h10, Complex.mem_slitPlane_iff]
  dsimp
  by_cases hsin : Real.sin (v 0) = 0
  · left
    have hcos : 0 < Real.cos (v 0) := Real.cos_pos_of_mem_Ioo (by
      have hv' : -Real.pi < v 0 ∧ v 0 < Real.pi := hv
      by_contra hc
      rcases le_or_gt (v 0) (-Real.pi / 2) with hle | hgt
      · have hlt : v 0 < 0 := by linarith [Real.pi_pos]
        have := Real.sin_neg_of_neg_of_neg_pi_lt hlt hv'.1; linarith
      · rcases lt_or_ge (v 0) (Real.pi / 2) with hlt2 | hge2
        · exact hc ⟨by linarith, hlt2⟩
        · have hpos : 0 < v 0 := by linarith [Real.pi_pos]
          have := Real.sin_pos_of_pos_of_lt_pi hpos hv'.2; linarith)
    exact mul_pos (Real.exp_pos _) hcos
  · right; exact mul_ne_zero (Real.exp_pos _).ne' hsin

private lemma chartPos_right_inv {v : E3} (hv : v ∈ Vchart) :
    chartPosMat (iwMap v).mat = v := by
  have h00 : (iwMap v).mat 0 0 = Real.exp (v 1) * Real.cos (v 0) := by
    simp [iwMap, rotSL, diagSL, unipSL]; ring
  have h10 : (iwMap v).mat 1 0 = Real.exp (v 1) * Real.sin (v 0) := by
    simp [iwMap, rotSL, diagSL, unipSL]; ring
  have h01 : (iwMap v).mat 0 1 =
      Real.exp (v 1) * Real.cos (v 0) * v 2 - Real.exp (-v 1) * Real.sin (v 0) := by
    simp [iwMap, rotSL, diagSL, unipSL]; ring
  have h11 : (iwMap v).mat 1 1 =
      Real.exp (v 1) * Real.sin (v 0) * v 2 + Real.exp (-v 1) * Real.cos (v 0) := by
    simp [iwMap, rotSL, diagSL, unipSL]; ring
  have hsq : (iwMap v).mat 0 0 ^ 2 + (iwMap v).mat 1 0 ^ 2 = Real.exp (2 * v 1) := by
    rw [h00, h10]
    have hcs := Real.sin_sq_add_cos_sq (v 0)
    have he2 : Real.exp (v 1) ^ 2 = Real.exp (2 * v 1) := by rw [sq, ← Real.exp_add]; ring_nf
    calc (Real.exp (v 1) * Real.cos (v 0)) ^ 2 + (Real.exp (v 1) * Real.sin (v 0)) ^ 2
        = Real.exp (v 1) ^ 2 * (Real.sin (v 0) ^ 2 + Real.cos (v 0) ^ 2) := by ring
      _ = Real.exp (2 * v 1) := by rw [hcs, mul_one, he2]
  have hdot : (iwMap v).mat 0 0 * (iwMap v).mat 0 1 + (iwMap v).mat 1 0 * (iwMap v).mat 1 1 =
      Real.exp (2 * v 1) * v 2 := by
    rw [h00, h10, h01, h11]
    have hcs := Real.sin_sq_add_cos_sq (v 0)
    have he2 : Real.exp (v 1) ^ 2 = Real.exp (2 * v 1) := by rw [sq, ← Real.exp_add]; ring_nf
    calc _ = Real.exp (v 1) ^ 2 * (Real.sin (v 0) ^ 2 + Real.cos (v 0) ^ 2) * v 2 := by ring
      _ = Real.exp (2 * v 1) * v 2 := by rw [hcs, mul_one, he2]
  have harg : Complex.arg ⟨(iwMap v).mat 0 0, (iwMap v).mat 1 0⟩ = v 0 := by
    have hzeq : (⟨(iwMap v).mat 0 0, (iwMap v).mat 1 0⟩ : ℂ) =
        (Real.exp (v 1) : ℂ) * (Complex.cos (v 0 : ℂ) + Complex.sin (v 0 : ℂ) * Complex.I) := by
      have h1 : (⟨(iwMap v).mat 0 0, (iwMap v).mat 1 0⟩ : ℂ) =
          (Real.exp (v 1) : ℂ) * ((Real.cos (v 0) : ℂ) + (Real.sin (v 0) : ℂ) * Complex.I) := by
        apply Complex.ext
        · change (iwMap v).mat 0 0 = _
          rw [h00]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
        · change (iwMap v).mat 1 0 = _
          rw [h10]
          simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
      rwa [Complex.ofReal_cos, Complex.ofReal_sin] at h1
    rw [hzeq]
    exact Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos (v 1)) ⟨hv.1, hv.2.le⟩
  ext i; fin_cases i
  · simp [chartPosMat, harg]
  · simp [chartPosMat, hsq, Real.log_exp]
  · have hne : Real.exp (2 * v 1) ≠ 0 := (Real.exp_pos _).ne'
    simp [chartPosMat, hsq, hdot, mul_div_cancel_left₀ _ hne]

private noncomputable def chartPos : OpenPartialHomeomorph SL2 E3 where
  toFun g := chartPosMat g.mat
  invFun := iwMap
  source := Upos
  target := Vchart
  map_source' g hg := by
    change Complex.arg ⟨g.mat 0 0, g.mat 1 0⟩ ∈ Ioo (-Real.pi) Real.pi
    refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi => ?_⟩
    rw [Complex.arg_eq_pi_iff] at hpi
    rcases Complex.mem_slitPlane_iff.mp hg with h1 | h2
    · dsimp at h1 hpi; linarith [hpi.1]
    · dsimp at h2 hpi; exact h2 hpi.2
  map_target' _ hv := iwMap_mem_Upos hv
  left_inv' _ hg := chartPos_left_inv hg
  right_inv' _ hv := chartPos_right_inv hv
  open_source := isOpen_Upos
  open_target := isOpen_Vchart
  continuousOn_toFun g hg :=
    ((contDiffAt_chartPosMat hg).continuousAt.comp continuous_mat.continuousAt).continuousWithinAt
  continuousOn_invFun := continuous_iwMap.continuousOn

private def negSL (g : SL2) : SL2 := ⟨-g.mat, by simp [Matrix.det_fin_two, ← g.det_eq]⟩

private lemma negSL_involutive : Function.Involutive negSL := fun g => SL2.ext (neg_neg g.mat)

private lemma continuous_negSL : Continuous negSL := by
  rw [isInducing_mat.continuous_iff]; exact continuous_mat.neg

private noncomputable def chartNeg : OpenPartialHomeomorph SL2 E3 where
  toFun g := chartPosMat (-g.mat)
  invFun v := negSL (iwMap v)
  source := negSL ⁻¹' Upos
  target := Vchart
  map_source' g hg := chartPos.map_source hg
  map_target' v hv := by
    change negSL (negSL (iwMap v)) ∈ Upos
    rw [negSL_involutive]; exact iwMap_mem_Upos hv
  left_inv' g hg := by
    have := chartPos_left_inv (g := negSL g) hg
    change iwMap (chartPosMat (-g.mat)) = negSL g at this
    rw [this, negSL_involutive]
  right_inv' v hv := by
    simp [negSL, chartPos_right_inv hv]
  open_source := isOpen_Upos.preimage continuous_negSL
  open_target := isOpen_Vchart
  continuousOn_toFun g hg := by
    have hneg : Continuous (fun x : SL2 => -x.mat) := continuous_mat.neg
    have hca : ContinuousAt chartPosMat (-g.mat) := (contDiffAt_chartPosMat hg).continuousAt
    exact (ContinuousAt.comp (g := chartPosMat) (f := fun x : SL2 => -x.mat)
      hca hneg.continuousAt).continuousWithinAt
  continuousOn_invFun := (continuous_negSL.comp continuous_iwMap).continuousOn

private lemma mem_Upos_or_neg (g : SL2) : g ∈ Upos ∨ g ∈ negSL ⁻¹' Upos := by
  by_cases hg : g ∈ Upos
  · exact Or.inl hg
  · right
    change (⟨-g.mat 0 0, -g.mat 1 0⟩ : ℂ) ∈ Complex.slitPlane
    change ¬ ((⟨g.mat 0 0, g.mat 1 0⟩ : ℂ) ∈ Complex.slitPlane) at hg
    rw [Complex.mem_slitPlane_iff] at hg
    push Not at hg; dsimp at hg
    rw [Complex.mem_slitPlane_iff]; left; dsimp
    have hpos := colNormSq_pos g
    rw [hg.2] at hpos
    have hne : g.mat 0 0 ≠ 0 := by intro h0; rw [h0] at hpos; norm_num at hpos
    have hlt : g.mat 0 0 < 0 := lt_of_le_of_ne hg.1 hne
    linarith

private noncomputable instance : ChartedSpace E3 SL2 where
  atlas := {chartPos, chartNeg}
  chartAt g := open Classical in if g ∈ Upos then chartPos else chartNeg
  mem_chart_source g := by
    classical
    by_cases hg : g ∈ Upos
    · simp [hg]; exact hg
    · simp [hg]; exact (mem_Upos_or_neg g).resolve_left hg
  chart_mem_atlas g := by
    classical
    by_cases hg : g ∈ Upos <;> simp [hg]

private lemma chart_inv_contDiff (e : OpenPartialHomeomorph SL2 E3)
    (he : e ∈ ({chartPos, chartNeg} : Set (OpenPartialHomeomorph SL2 E3))) :
    ContDiff ℝ ⊤ (fun v : E3 => (e.symm v).mat) := by
  rcases he with rfl | rfl
  · exact contDiff_iwMap_mat
  · exact contDiff_iwMap_mat.neg

private lemma chart_toFun_contDiffAt (e : OpenPartialHomeomorph SL2 E3)
    (he : e ∈ ({chartPos, chartNeg} : Set (OpenPartialHomeomorph SL2 E3)))
    {g : SL2} (hg : g ∈ e.source) :
    ∃ f : M2 → E3, ContDiffAt ℝ ⊤ f g.mat ∧ ∀ x : SL2, e x = f x.mat := by
  rcases he with rfl | rfl
  · exact ⟨chartPosMat, contDiffAt_chartPosMat hg, fun _ => rfl⟩
  · refine ⟨fun A => chartPosMat (-A), ?_, fun _ => rfl⟩
    have hneg : ContDiffAt ℝ ⊤ (fun A : M2 => -A) g.mat := contDiff_neg.contDiffAt
    have hcp : ContDiffAt ℝ ⊤ chartPosMat (-g.mat) := contDiffAt_chartPosMat hg
    exact ContDiffAt.comp (g := chartPosMat) g.mat hcp hneg

private instance : IsManifold (𝓡 3) ⊤ SL2 where
  compatible := by
    intro e e' he he'
    have hsmooth : ∀ (a b : OpenPartialHomeomorph SL2 E3),
        a ∈ ({chartPos, chartNeg} : Set _) → b ∈ ({chartPos, chartNeg} : Set _) →
        ContDiffOn ℝ ⊤ (b ∘ a.symm) (a.symm ⁻¹' b.source ∩ a.target) := by
      intro a b ha hb v hv
      rcases chart_toFun_contDiffAt b hb hv.1 with ⟨fb, hfb, hbeq⟩
      refine ((hfb.comp v (chart_inv_contDiff a ha).contDiffAt).contDiffWithinAt).congr
        (fun w _ => by simp [hbeq]) (by simp [hbeq])
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩
    · intro v hv
      have hvt : v ∈ e.target := hv.1.1
      have hvs : e.symm v ∈ e'.source := hv.1.2
      exact (hsmooth e e' he he' v ⟨hvs, hvt⟩).mono fun w hw => ⟨hw.1.2, hw.1.1⟩
    · intro v hv
      have hvt : v ∈ e'.target := hv.1.1
      have hvs : e'.symm v ∈ e.source := hv.1.2
      exact (hsmooth e' e he' he v ⟨hvs, hvt⟩).mono fun w hw => ⟨hw.1.2, hw.1.1⟩

private lemma contMDiff_of_mat_map (f : E3 → SL2)
    (hf : ContDiff ℝ ⊤ (fun x : E3 => (f x).mat)) :
    ContMDiff (𝓡 3) (𝓡 3) ⊤ f := by
  have hcont : Continuous f := by rw [isInducing_mat.continuous_iff]; exact hf.continuous
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hcont.continuousAt, ?_⟩
  have hcy : chartAt E3 (f x) ∈ ({chartPos, chartNeg} : Set _) := chart_mem_atlas E3 (f x)
  have hfx : f x ∈ (chartAt E3 (f x)).source := mem_chart_source E3 (f x)
  rcases chart_toFun_contDiffAt (chartAt E3 (f x)) hcy hfx with ⟨fb, hfb, hbeq⟩
  refine ((hfb.comp x hf.contDiffAt).contDiffWithinAt).congr
    (fun w _ => hbeq (f w)) (hbeq (f x))

private instance : LieGroup (𝓡 3) ⊤ SL2 where
  contMDiff_mul := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨continuous_mul.continuousAt, ?_⟩
    have hc1 : chartAt E3 p.1 ∈ ({chartPos, chartNeg} : Set _) := chart_mem_atlas E3 p.1
    have hc2 : chartAt E3 p.2 ∈ ({chartPos, chartNeg} : Set _) := chart_mem_atlas E3 p.2
    have hcy : chartAt E3 (p.1 * p.2) ∈ ({chartPos, chartNeg} : Set _) :=
      chart_mem_atlas E3 (p.1 * p.2)
    set q : E3 × E3 := (chartAt E3 p.1 p.1, chartAt E3 p.2 p.2)
    have hq1 : (chartAt E3 p.1).symm q.1 = p.1 :=
      (chartAt E3 p.1).left_inv (mem_chart_source E3 p.1)
    have hq2 : (chartAt E3 p.2).symm q.2 = p.2 :=
      (chartAt E3 p.2).left_inv (mem_chart_source E3 p.2)
    have hprod : (chartAt E3 p.1).symm q.1 * (chartAt E3 p.2).symm q.2 ∈
        (chartAt E3 (p.1 * p.2)).source := by
      rw [hq1, hq2]; exact mem_chart_source E3 (p.1 * p.2)
    rcases chart_toFun_contDiffAt (chartAt E3 (p.1 * p.2)) hcy hprod with ⟨fb, hfb, hbeq⟩
    have hmul : ContDiff ℝ ⊤ (fun w : E3 × E3 =>
        ((chartAt E3 p.1).symm w.1).mat * ((chartAt E3 p.2).symm w.2).mat) :=
      ((chart_inv_contDiff _ hc1).comp contDiff_fst).mul
        ((chart_inv_contDiff _ hc2).comp contDiff_snd)
    refine ((hfb.comp q hmul.contDiffAt).contDiffWithinAt).congr
      (fun w _ => hbeq ((chartAt E3 p.1).symm w.1 * (chartAt E3 p.2).symm w.2))
      (hbeq ((chartAt E3 p.1).symm q.1 * (chartAt E3 p.2).symm q.2))
  contMDiff_inv := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt, ?_⟩
    have hcx : chartAt E3 x ∈ ({chartPos, chartNeg} : Set _) := chart_mem_atlas E3 x
    have hcy : chartAt E3 x⁻¹ ∈ ({chartPos, chartNeg} : Set _) := chart_mem_atlas E3 x⁻¹
    set q : E3 := chartAt E3 x x
    have hqx : (chartAt E3 x).symm q = x := (chartAt E3 x).left_inv (mem_chart_source E3 x)
    have hinv : ((chartAt E3 x).symm q)⁻¹ ∈ (chartAt E3 x⁻¹).source := by
      rw [hqx]; exact mem_chart_source E3 x⁻¹
    rcases chart_toFun_contDiffAt (chartAt E3 x⁻¹) hcy hinv with ⟨fb, hfb, hbeq⟩
    have hadj : ContDiff ℝ ⊤ adjM2 := by
      refine contDiff_of_entries fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact contDiff_entry 1 1
      · exact (contDiff_entry 0 1).neg
      · exact (contDiff_entry 1 0).neg
      · exact contDiff_entry 0 0
    have hfn : ContDiff ℝ ⊤ (fun w : E3 => adjM2 ((chartAt E3 x).symm w).mat) :=
      hadj.comp (chart_inv_contDiff _ hcx)
    refine ((hfb.comp q hfn.contDiffAt).contDiffWithinAt).congr
      (fun w _ => hbeq ((chartAt E3 x).symm w)⁻¹)
      (hbeq ((chartAt E3 x).symm q)⁻¹)

/-! #### Lie algebra `𝔰𝔩₂(ℝ)` and `SemisimpleIwasawaData 3 SL2` -/

private abbrev sl2Alg := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

private lemma mem_sl2Alg_iff (A : M2) : A ∈ sl2Alg ↔ A.trace = 0 := Iff.rfl

private def bH : sl2Alg := ⟨!![1, 0; 0, -1], by rw [mem_sl2Alg_iff]; simp [Matrix.trace_fin_two]⟩
private def bE : sl2Alg := ⟨!![0, 1; 0, 0], by rw [mem_sl2Alg_iff]; simp [Matrix.trace_fin_two]⟩
private def bF : sl2Alg := ⟨!![0, 0; 1, 0], by rw [mem_sl2Alg_iff]; simp [Matrix.trace_fin_two]⟩

private def sl2Equiv : (Fin 3 → ℝ) ≃ₗ[ℝ] sl2Alg where
  toFun v := v 0 • bH + v 1 • bE + v 2 • bF
  map_add' u v := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [bH, bE, bF]; try ring)
  map_smul' c v := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [bH, bE, bF]
  invFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  left_inv v := by ext k; fin_cases k <;> simp [bH, bE, bF]
  right_inv X := by
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      have : X.1.trace = 0 := (mem_sl2Alg_iff X.1).mp X.2
      simpa [Matrix.trace_fin_two] using this
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [bH, bE, bF]; try linarith)

private noncomputable def sl2Basis : Module.Basis (Fin 3) ℝ sl2Alg :=
  Module.Basis.ofEquivFun sl2Equiv.symm

private lemma finrank_sl2Alg : Module.finrank ℝ sl2Alg = 3 := by
  rw [Module.finrank_eq_card_basis sl2Basis, Fintype.card_fin]

private lemma hasDerivAt_matrix_entry {f : ℝ → M2} {f' : M2} {t₀ : ℝ}
    (h : HasDerivAt f f' t₀) (i j : Fin 2) :
    HasDerivAt (fun t => f t i j) (f' i j) t₀ := by
  let ev : M2 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact ev.hasFDerivAt.comp_hasDerivAt t₀ h

private lemma hasDerivAt_exp_smul_at (A : M2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t := by
  have h0 : HasDerivAt (fun h : ℝ => NormedSpace.exp (h • A)) A 0 := by
    have h1 : HasFDerivAt (NormedSpace.exp : M2 → M2)
        (ContinuousLinearMap.id ℝ M2) ((0 : ℝ) • A) := by
      rw [zero_smul]; exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M2)).hasFDerivAt
    have h2 : HasDerivAt (fun h : ℝ => h • A) ((1 : ℝ) • A) 0 := (hasDerivAt_id (0 : ℝ)).smul_const A
    rw [one_smul] at h2
    exact h1.comp_hasDerivAt 0 h2
  have hmul0 : HasDerivAt (fun h : ℝ => NormedSpace.exp (t • A) * NormedSpace.exp (h • A))
      (NormedSpace.exp (t • A) * A) 0 := by
    let lm : M2 →L[ℝ] M2 := ContinuousLinearMap.mul ℝ M2 (NormedSpace.exp (t • A))
    exact lm.hasFDerivAt.comp_hasDerivAt 0 h0
  have hsh : HasDerivAt (fun s : ℝ => s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hmul : HasDerivAt (fun h : ℝ => NormedSpace.exp (t • A) * NormedSpace.exp (h • A))
      (NormedSpace.exp (t • A) * A) (t - t) := by rwa [sub_self]
  have hcomp : HasDerivAt
      (fun s : ℝ => NormedSpace.exp (t • A) * NormedSpace.exp ((s - t) • A))
      (NormedSpace.exp (t • A) * A) t := by
    have hc := HasDerivAt.scomp (h := fun s : ℝ => s - t) t hmul hsh
    rw [one_smul] at hc
    exact hc
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change NormedSpace.exp (s • A) = NormedSpace.exp (t • A) * NormedSpace.exp ((s - t) • A)
  have hadd := NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left t |>.smul_right (s - t))
  rw [← add_smul, add_sub_cancel] at hadd
  exact hadd

/-- Jacobi's formula `det(exp A) = exp(tr A)` for `2 × 2` real matrices (by ODE uniqueness). -/
private lemma det_exp_M2 (A : M2) : (NormedSpace.exp A).det = Real.exp A.trace := by
  let g : ℝ → ℝ := fun t => Real.exp (-t * A.trace) * (NormedSpace.exp (t • A)).det
  have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have he := hasDerivAt_exp_smul_at A t
    set E := NormedSpace.exp (t • A)
    have hd_det : HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • A)).det)
        (A.trace * E.det) t := by
      simp_rw [Matrix.det_fin_two]
      have h00 := hasDerivAt_matrix_entry he 0 0
      have h01 := hasDerivAt_matrix_entry he 0 1
      have h10 := hasDerivAt_matrix_entry he 1 0
      have h11 := hasDerivAt_matrix_entry he 1 1
      have hraw := (h00.mul h11).sub (h01.mul h10)
      have heq : (E * A) 0 0 * E 1 1 + E 0 0 * (E * A) 1 1 -
          ((E * A) 0 1 * E 1 0 + E 0 1 * (E * A) 1 0) =
          A.trace * (E 0 0 * E 1 1 - E 0 1 * E 1 0) := by
        simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rwa [heq] at hraw
    have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (-s * A.trace))
        (-A.trace * Real.exp (-t * A.trace)) t := by
      have h1 : HasDerivAt (fun s : ℝ => -s * A.trace) (-1 * A.trace) t :=
        ((hasDerivAt_id t).neg).mul_const A.trace
      have h2 := h1.exp
      have heq : Real.exp (-t * A.trace) * (-1 * A.trace) =
          -A.trace * Real.exp (-t * A.trace) := by ring
      rwa [heq] at h2
    have hmul := hd_exp.mul hd_det
    have heq : -A.trace * Real.exp (-t * A.trace) * E.det +
        Real.exp (-t * A.trace) * (A.trace * E.det) = 0 := by ring
    rwa [heq] at hmul
  have hconst : g 1 = g 0 :=
    is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
      (fun t => (hderiv t).deriv) 1 0
  simp only [g, neg_mul, one_mul, one_smul, zero_mul, neg_zero, zero_smul, Real.exp_zero,
    NormedSpace.exp_zero, Matrix.det_one, mul_one] at hconst
  have hmul := congrArg (Real.exp A.trace * ·) hconst
  simp only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

private noncomputable def expSL (X : sl2Alg) : SL2 :=
  ⟨NormedSpace.exp (X : M2), by
    rw [det_exp_M2, (mem_sl2Alg_iff X.1).mp X.2, Real.exp_zero]⟩

private lemma expSL_zero : expSL 0 = 1 := SL2.ext (by simp [expSL, NormedSpace.exp_zero])

private lemma expSL_add_of_comm {X Y : sl2Alg} (h : Commute (X : M2) (Y : M2)) :
    expSL (X + Y) = expSL X * expSL Y :=
  SL2.ext (NormedSpace.exp_add_of_commute h)

private lemma expSL_add_smul (s t : ℝ) (X : sl2Alg) :
    expSL ((s + t) • X) = expSL (s • X) * expSL (t • X) := by
  rw [add_smul]
  exact expSL_add_of_comm ((Commute.refl (X : M2)).smul_left s |>.smul_right t)

private lemma smooth_expSL (e : E3 ≃ₗ[ℝ] sl2Alg) :
    ContMDiff (𝓡 3) (𝓡 3) ⊤ (expSL ∘ e) := by
  let subL : sl2Alg →ₗ[ℝ] M2 :=
    { toFun := fun X => X.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hlin : ContDiff ℝ ⊤ (fun v : E3 => ((e v : sl2Alg) : M2)) :=
    (subL.comp e.toLinearMap).toContinuousLinearMap.contDiff
  have hexp : ContDiff ℝ ⊤ (NormedSpace.exp : M2 → M2) :=
    contDiff_iff_contDiffAt.mpr fun A => (NormedSpace.exp_analytic A).contDiffAt
  exact contMDiff_of_mat_map (expSL ∘ e) (hexp.comp hlin)

private lemma expSL_localHomeo :
    ∃ (U : Set sl2Alg) (V : Set SL2),
      IsOpen U ∧ (0 : sl2Alg) ∈ U ∧ IsOpen V ∧ (1 : SL2) ∈ V ∧ Set.BijOn expSL U V := by
  have hstrict : HasStrictFDerivAt (NormedSpace.exp : M2 → M2)
      (ContinuousLinearEquiv.refl ℝ M2 : M2 →L[ℝ] M2) 0 := hasStrictFDerivAt_exp_zero
  let φ := hstrict.toOpenPartialHomeomorph (NormedSpace.exp : M2 → M2)
  refine ⟨Subtype.val ⁻¹' φ.source, SL2.mat ⁻¹' φ.target,
    φ.open_source.preimage continuous_subtype_val, ?_,
    φ.open_target.preimage continuous_mat, ?_, ?_⟩
  · exact hstrict.mem_toOpenPartialHomeomorph_source
  · change (1 : M2) ∈ φ.target
    rw [← (NormedSpace.exp_zero : NormedSpace.exp (0 : M2) = 1)]
    exact φ.map_source hstrict.mem_toOpenPartialHomeomorph_source
  · refine ⟨fun X hX => φ.map_source hX, fun X hX Y hY hXY => ?_, fun g hg => ?_⟩
    · exact Subtype.ext (φ.injOn hX hY (congrArg SL2.mat hXY))
    · set A : M2 := φ.symm g.mat
      have hAs : A ∈ φ.source := φ.map_target hg
      have hAexp : NormedSpace.exp A = g.mat := φ.right_inv hg
      have htr : A ∈ sl2Alg := by
        rw [mem_sl2Alg_iff]
        have hdet : (NormedSpace.exp A).det = 1 := by rw [hAexp, g.det_eq]
        rwa [det_exp_M2, Real.exp_eq_one_iff] at hdet
      exact ⟨⟨A, htr⟩, hAs, SL2.ext hAexp⟩

private def toUnit (g : SL2) : M2ˣ where
  val := g.mat
  inv := adjM2 g.mat
  val_inv := mul_adjM2 g.mat g.det_eq
  inv_val := adjM2_mul g.mat g.det_eq

private def AdSL (g : SL2) : sl2Alg ≃ₗ⁅ℝ⁆ sl2Alg where
  toFun X := ⟨g.mat * X.1 * adjM2 g.mat, by
    rw [mem_sl2Alg_iff, Matrix.trace_mul_cycle, adjM2_mul g.mat g.det_eq, one_mul]
    exact (mem_sl2Alg_iff X.1).mp X.2⟩
  invFun X := ⟨adjM2 g.mat * X.1 * g.mat, by
    rw [mem_sl2Alg_iff, Matrix.trace_mul_cycle, mul_adjM2 g.mat g.det_eq, one_mul]
    exact (mem_sl2Alg_iff X.1).mp X.2⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp)
  left_inv X := Subtype.ext (by
    change adjM2 g.mat * (g.mat * X.1 * adjM2 g.mat) * g.mat = X.1
    calc adjM2 g.mat * (g.mat * X.1 * adjM2 g.mat) * g.mat
        = (adjM2 g.mat * g.mat) * X.1 * (adjM2 g.mat * g.mat) := by simp [mul_assoc]
      _ = X.1 := by rw [adjM2_mul g.mat g.det_eq, one_mul, mul_one])
  right_inv X := Subtype.ext (by
    change g.mat * (adjM2 g.mat * X.1 * g.mat) * adjM2 g.mat = X.1
    calc g.mat * (adjM2 g.mat * X.1 * g.mat) * adjM2 g.mat
        = (g.mat * adjM2 g.mat) * X.1 * (g.mat * adjM2 g.mat) := by simp [mul_assoc]
      _ = X.1 := by rw [mul_adjM2 g.mat g.det_eq, one_mul, mul_one])
  map_lie' {X Y} := Subtype.ext (by
    change g.mat * (X.1 * Y.1 - Y.1 * X.1) * adjM2 g.mat =
      (g.mat * X.1 * adjM2 g.mat) * (g.mat * Y.1 * adjM2 g.mat) -
      (g.mat * Y.1 * adjM2 g.mat) * (g.mat * X.1 * adjM2 g.mat)
    have h := adjM2_mul g.mat g.det_eq
    calc g.mat * (X.1 * Y.1 - Y.1 * X.1) * adjM2 g.mat
        = g.mat * X.1 * (adjM2 g.mat * g.mat) * Y.1 * adjM2 g.mat -
          g.mat * Y.1 * (adjM2 g.mat * g.mat) * X.1 * adjM2 g.mat := by
            rw [h]; simp [mul_sub, sub_mul, mul_assoc]
      _ = _ := by simp [mul_assoc])

private lemma AdSL_mul (g₁ g₂ : SL2) : AdSL (g₁ * g₂) = (AdSL g₂).trans (AdSL g₁) := by
  ext X i j
  have hadj : adjM2 (g₁.mat * g₂.mat) = adjM2 g₂.mat * adjM2 g₁.mat := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [adjM2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  change ((g₁.mat * g₂.mat) * X.1 * adjM2 (g₁.mat * g₂.mat)) i j =
    (g₁.mat * (g₂.mat * X.1 * adjM2 g₂.mat) * adjM2 g₁.mat) i j
  rw [hadj]; simp [mul_assoc]

private lemma AdSL_expSL_comm (g : SL2) (X : sl2Alg) :
    g * expSL X * g⁻¹ = expSL (AdSL g X) :=
  SL2.ext (Matrix.exp_units_conj (toUnit g) X.1).symm

private lemma hasDerivAt_exp_smul (X : M2) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_at X 0

private instance : TopologicalSpace sl2Alg :=
  TopologicalSpace.induced (Subtype.val : sl2Alg → M2) inferInstance

private lemma isInducing_sl2Alg : Topology.IsInducing (Subtype.val : sl2Alg → M2) := ⟨rfl⟩

private instance : T2Space sl2Alg :=
  (Topology.IsEmbedding.mk isInducing_sl2Alg Subtype.val_injective).t2Space

private instance : IsTopologicalAddGroup sl2Alg :=
  Topology.IsInducing.topologicalAddGroup
    (f := AddSubgroup.subtype sl2Alg.toAddSubgroup) isInducing_sl2Alg

private instance : ContinuousSMul ℝ sl2Alg where
  continuous_smul := by
    rw [isInducing_sl2Alg.continuous_iff]
    exact continuous_fst.smul (isInducing_sl2Alg.continuous.comp continuous_snd)

private lemma hasDerivAt_AdSL (X Y : sl2Alg) :
    HasDerivAt (fun t : ℝ => AdSL (expSL (t • X)) Y) ⁅X, Y⁆ 0 := by
  have heq : (fun t : ℝ => (AdSL (expSL (t • X)) Y : M2)) =
      fun t => NormedSpace.exp (t • X.1) * Y.1 * NormedSpace.exp (t • (-X.1)) := by
    ext t i j
    have hinv : adjM2 (expSL (t • X)).mat = NormedSpace.exp (t • (-X.1)) := by
      have h1 : (expSL (t • X)).mat * (expSL (-t • X)).mat = 1 := by
        simpa [expSL_zero] using (congrArg SL2.mat (expSL_add_smul t (-t) X)).symm
      have hmul : adjM2 (expSL (t • X)).mat * ((expSL (t • X)).mat * (expSL (-t • X)).mat) =
          adjM2 (expSL (t • X)).mat := by rw [h1, mul_one]
      rw [← mul_assoc, adjM2_mul _ (expSL (t • X)).det_eq, one_mul] at hmul
      rw [← hmul]; simp [expSL, smul_neg, neg_smul]
    change ((expSL (t • X)).mat * Y.1 * adjM2 (expSL (t • X)).mat) i j = _
    rw [hinv]; rfl
  have hd1 := hasDerivAt_exp_smul X.1
  have hd2 := hasDerivAt_exp_smul (-X.1)
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X.1) * Y.1) (X.1 * Y.1) 0 := by
    let rm : M2 →L[ℝ] M2 := (ContinuousLinearMap.mul ℝ M2).flip Y.1
    exact rm.hasFDerivAt.comp_hasDerivAt 0 hd1
  have hprod : HasDerivAt
      (fun t : ℝ => (NormedSpace.exp (t • X.1) * Y.1) * NormedSpace.exp (t • (-X.1)))
      (X.1 * Y.1 - Y.1 * X.1) 0 := by
    have hraw := h1.mul hd2
    have h0e : X.1 * Y.1 * NormedSpace.exp ((0 : ℝ) • -X.1) +
        NormedSpace.exp ((0 : ℝ) • X.1) * Y.1 * -X.1 = X.1 * Y.1 - Y.1 * X.1 := by
      simp [NormedSpace.exp_zero, sub_eq_add_neg]
    rwa [h0e] at hraw
  rw [← heq] at hprod
  have hsub : HasDerivAt (fun t : ℝ => sl2Equiv.symm (AdSL (expSL (t • X)) Y))
      (sl2Equiv.symm ⁅X, Y⁆) 0 := by
    rw [hasDerivAt_pi]; intro k
    fin_cases k
    · exact hasDerivAt_matrix_entry hprod 0 0
    · exact hasDerivAt_matrix_entry hprod 0 1
    · exact hasDerivAt_matrix_entry hprod 1 0
  let hcontL : (Fin 3 → ℝ) →L[ℝ] sl2Alg := sl2Equiv.toLinearMap.toContinuousLinearMap
  have hres : HasDerivAt (fun t : ℝ => hcontL (sl2Equiv.symm (AdSL (expSL (t • X)) Y)))
      (hcontL (sl2Equiv.symm ⁅X, Y⁆)) 0 :=
    hcontL.hasFDerivAt.comp_hasDerivAt 0 hsub
  have hev : ∀ Z : sl2Alg, hcontL (sl2Equiv.symm Z) = Z := fun Z => sl2Equiv.apply_symm_apply Z
  simp_rw [hev] at hres
  exact hres

private def thetaSL : sl2Alg ≃ₗ⁅ℝ⁆ sl2Alg where
  toFun X := ⟨-X.1.transpose, by
    rw [mem_sl2Alg_iff, Matrix.trace_neg, Matrix.trace_transpose, (mem_sl2Alg_iff X.1).mp X.2,
      neg_zero]⟩
  invFun X := ⟨-X.1.transpose, by
    rw [mem_sl2Alg_iff, Matrix.trace_neg, Matrix.trace_transpose, (mem_sl2Alg_iff X.1).mp X.2,
      neg_zero]⟩
  map_add' X Y := Subtype.ext (by ext i j; simp; ring)
  map_smul' c X := Subtype.ext (by ext i j; simp)
  left_inv X := Subtype.ext (by ext i j; simp)
  right_inv X := Subtype.ext (by ext i j; simp)
  map_lie' {X Y} := Subtype.ext (by
    change -(X.1 * Y.1 - Y.1 * X.1).transpose =
      (-X.1.transpose) * (-Y.1.transpose) - (-Y.1.transpose) * (-X.1.transpose)
    simp [Matrix.transpose_sub, Matrix.transpose_mul])

private lemma thetaSL_involutive : Function.Involutive thetaSL :=
  fun X => thetaSL.left_inv X

private lemma lie_sl2_eq (X Y : sl2Alg) : (⁅X, Y⁆ : M2) = X.1 * Y.1 - Y.1 * X.1 := rfl

private lemma killing_pos_sl2 (X : sl2Alg) (hX : X ≠ 0) :
    0 < -LieModule.traceForm ℝ sl2Alg sl2Alg X (thetaSL X) := by
  change 0 < -LinearMap.trace ℝ sl2Alg
    ((LieAlgebra.ad ℝ sl2Alg X) ∘ₗ (LieAlgebra.ad ℝ sl2Alg (thetaSL X)))
  rw [LinearMap.trace_eq_matrix_trace ℝ sl2Basis]
  set a := X.1 0 0
  set b := X.1 0 1
  set c := X.1 1 0
  have hd : X.1 1 1 = -a := by
    have htr : X.1.trace = 0 := (mem_sl2Alg_iff X.1).mp X.2
    have : X.1 0 0 + X.1 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr
    linarith
  have hbasis (k : Fin 3) : sl2Basis k = (![bH, bE, bF] : Fin 3 → sl2Alg) k := by
    fin_cases k <;> simp [sl2Basis, sl2Equiv]
  have hrepr (Z : sl2Alg) (k : Fin 3) :
      sl2Basis.repr Z k = (![Z.1 0 0, Z.1 0 1, Z.1 1 0] : Fin 3 → ℝ) k := by
    simp [sl2Basis, sl2Equiv]
  have hval : (LinearMap.toMatrix sl2Basis sl2Basis
      ((LieAlgebra.ad ℝ sl2Alg X) ∘ₗ (LieAlgebra.ad ℝ sl2Alg (thetaSL X)))).trace =
      -(8 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2) := by
    have hmat : ∀ (U V : sl2Alg) (i j : Fin 2),
        (⁅U, V⁆ : sl2Alg).1 i j =
          (U.1 i 0 * V.1 0 j + U.1 i 1 * V.1 1 j) - (V.1 i 0 * U.1 0 j + V.1 i 1 * U.1 1 j) := by
      intro U V i j
      change (U.1 * V.1 - V.1 * U.1) i j = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hθ (i j : Fin 2) : (thetaSL X).1 i j = -X.1 j i := rfl
    have hlie (U V : M2) (i j : Fin 2) :
        (U * V - V * U) i j = U i 0 * V 0 j + U i 1 * V 1 j - (V i 0 * U 0 j + V i 1 * U 1 j) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have he0 : (sl2Basis.repr ⁅X, ⁅thetaSL X, sl2Basis 0⁆⁆) 0 = -(2 * b ^ 2 + 2 * c ^ 2) := by
      rw [hbasis 0, hrepr]
      change (X.1 * ((thetaSL X).1 * bH.1 - bH.1 * (thetaSL X).1) -
        ((thetaSL X).1 * bH.1 - bH.1 * (thetaSL X).1) * X.1) 0 0 = _
      simp only [hlie, hθ, bH, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, b, c]; ring
    have he1 : (sl2Basis.repr ⁅X, ⁅thetaSL X, sl2Basis 1⁆⁆) 1 = -(4 * a ^ 2 + 2 * b ^ 2) := by
      rw [hbasis 1, hrepr]
      change (X.1 * ((thetaSL X).1 * bE.1 - bE.1 * (thetaSL X).1) -
        ((thetaSL X).1 * bE.1 - bE.1 * (thetaSL X).1) * X.1) 0 1 = _
      simp only [hlie, hθ, bE, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hd, a, b]; ring
    have he2 : (sl2Basis.repr ⁅X, ⁅thetaSL X, sl2Basis 2⁆⁆) 2 = -(4 * a ^ 2 + 2 * c ^ 2) := by
      rw [hbasis 2, hrepr]
      change (X.1 * ((thetaSL X).1 * bF.1 - bF.1 * (thetaSL X).1) -
        ((thetaSL X).1 * bF.1 - bF.1 * (thetaSL X).1) * X.1) 1 0 = _
      simp only [hlie, hθ, bF, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hd, a, c]; ring
    rw [Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
      Fin.isValue, he0, he1, he2]
    ring
  rw [hval, neg_neg]
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra hall; push Not at hall
    apply hX; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, hd, hall.1, hall.2.1, hall.2.2]
  rcases hne with ha | hb | hc
  · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha; positivity
  · have : 0 < b ^ 2 := sq_pos_of_ne_zero hb; positivity
  · have : 0 < c ^ 2 := sq_pos_of_ne_zero hc; positivity

private def Ksub : Subgroup SL2 where
  carrier := {g : SL2 | g.mat.transpose = adjM2 g.mat}
  one_mem' := by ext i j; fin_cases i <;> fin_cases j <;> simp [adjM2]
  mul_mem' {a b} ha hb := by
    change (a.mat * b.mat).transpose = adjM2 (a.mat * b.mat)
    have hadj : adjM2 (a.mat * b.mat) = adjM2 b.mat * adjM2 a.mat := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [adjM2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [Matrix.transpose_mul, ha, hb, hadj]
  inv_mem' {a} ha := by
    change (adjM2 a.mat).transpose = adjM2 (adjM2 a.mat)
    ext i j
    have hji := congrFun (congrFun ha j) i
    fin_cases i <;> fin_cases j <;> (simp [adjM2] at hji ⊢; linarith)

private lemma mem_Ksub_iff (g : SL2) :
    g ∈ Ksub ↔ g.mat 0 0 = g.mat 1 1 ∧ g.mat 0 1 = -g.mat 1 0 := by
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 1) 0
    simp [adjM2] at h1 h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [adjM2, h1, h2]

private lemma rotSL_mem_Ksub (θ : ℝ) : rotSL θ ∈ Ksub := by
  rw [mem_Ksub_iff]; simp [rotSL]

private lemma iwK_mem_Ksub (g : SL2) : iwK g ∈ Ksub := by
  rw [mem_Ksub_iff]; simp [iwK, neg_div]

private lemma Ksub_eq_range_rotSL : (Ksub : Set SL2) = range rotSL := by
  ext g; constructor
  · intro hg
    rcases mem_Ksub_iff g |>.mp hg with ⟨h1, h2⟩
    set z : ℂ := ⟨g.mat 0 0, g.mat 1 0⟩
    have hsq : g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2 = 1 := by
      have := g.det_eq; rw [Matrix.det_fin_two, ← h1, h2] at this; linarith
    have hnorm : ‖z‖ = 1 := by simp [Complex.norm_def, Complex.normSq_apply, z, ← sq, hsq]
    have hz : z ≠ 0 := by intro h0; simp [h0] at hnorm
    refine ⟨Complex.arg z, SL2.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotSL, Complex.cos_arg hz, Complex.sin_arg, hnorm, z, ← h1, h2]
  · rintro ⟨θ, rfl⟩; exact rotSL_mem_Ksub θ

private lemma isCompact_Ksub : IsCompact (Ksub : Set SL2) := by
  have hcont : Continuous rotSL := by
    rw [isInducing_mat.continuous_iff]
    exact continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> dsimp [rotSL] <;> fun_prop
  have himg : (Ksub : Set SL2) = rotSL '' Icc 0 (2 * Real.pi) := by
    rw [Ksub_eq_range_rotSL]
    ext g; constructor
    · rintro ⟨θ, rfl⟩
      set φ := θ - (2 * Real.pi) * ⌊θ / (2 * Real.pi)⌋
      have hpi : 0 < 2 * Real.pi := by positivity
      refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
      · have := Int.floor_le (θ / (2 * Real.pi))
        have := (le_div_iff₀ hpi).mp this; dsimp [φ]; linarith
      · have := Int.lt_floor_add_one (θ / (2 * Real.pi))
        have := (div_lt_iff₀ hpi).mp this; dsimp [φ]; linarith
      · apply SL2.ext; ext i j
        have hc : Real.cos φ = Real.cos θ := by
          dsimp [φ]
          rw [mul_comm (2 * Real.pi)]
          exact Real.cos_sub_int_mul_two_pi θ ⌊θ / (2 * Real.pi)⌋
        have hs : Real.sin φ = Real.sin θ := by
          dsimp [φ]
          rw [mul_comm (2 * Real.pi)]
          exact Real.sin_sub_int_mul_two_pi θ ⌊θ / (2 * Real.pi)⌋
        fin_cases i <;> fin_cases j <;> simp [rotSL, hc, hs]
    · rintro ⟨θ, -, rfl⟩; exact ⟨θ, rfl⟩
  rw [himg]; exact isCompact_Icc.image hcont

/-- Singular-value / Cartan decomposition `g = k₁ · diagSL(s) · k₂` with `k₁, k₂ ∈ Ksub` and
`0 ≤ s` (used both for maximal compactness of `SO(2)` and for the Jacobian integral). -/
private lemma cartan_decomp (g : SL2) :
    ∃ (k₁ k₂ : Ksub) (s : ℝ), 0 ≤ s ∧ g = k₁.1 * diagSL s * k₂.1 := by
  set P : M2 := g.mat.transpose * g.mat
  set p := P 0 0
  set q := P 0 1
  set r := P 1 1
  have hsym : P 1 0 = q := by simp [P, q, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hdetP : p * r - q ^ 2 = 1 := by
    have : P.det = 1 := by simp [P, g.det_eq]
    rw [Matrix.det_fin_two, hsym] at this; dsimp [p, q, r]; linarith
  have hp : 0 < p := by
    have hpeq : p = g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2 := by
      simp [p, P, Matrix.mul_apply, Fin.sum_univ_two, sq]
    rw [hpeq]; exact colNormSq_pos g
  have hdisc : 0 ≤ (p - r) ^ 2 + 4 * q ^ 2 := by positivity
  set d := Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)
  have hdsq : d ^ 2 = (p - r) ^ 2 + 4 * q ^ 2 := Real.sq_sqrt hdisc
  have hpr : 2 ≤ p + r := by
    have : (p + r) ^ 2 = (p - r) ^ 2 + 4 * q ^ 2 + 4 := by nlinarith
    have hpos : 0 < p + r := by
      have hr : 0 ≤ r := by
        have hreq : r = g.mat 0 1 ^ 2 + g.mat 1 1 ^ 2 := by
          simp [r, P, Matrix.mul_apply, Fin.sum_univ_two, sq]
        rw [hreq]; positivity
      linarith
    nlinarith
  set lam := (p + r + d) / 2
  have hlam1 : 1 ≤ lam := by dsimp [lam]; linarith [Real.sqrt_nonneg ((p - r) ^ 2 + 4 * q ^ 2)]
  have hlam_pos : 0 < lam := by linarith
  have hchar : (p - lam) * (r - lam) = q ^ 2 := by dsimp [lam]; nlinarith
  have heig : ∃ ux uy : ℝ, ux ^ 2 + uy ^ 2 = 1 ∧
      p * ux + q * uy = lam * ux ∧ q * ux + r * uy = lam * uy := by
    by_cases hq : q = 0
    · rcases le_or_gt r p with hrp | hpr'
      · have hd' : d = p - r := by
          have heq : (p - r) ^ 2 + 4 * q ^ 2 = (p - r) ^ 2 := by rw [hq]; ring
          change Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2) = p - r
          rw [heq, Real.sqrt_sq (sub_nonneg.mpr hrp)]
        refine ⟨1, 0, by norm_num, ?_, ?_⟩
        · have : lam = p := by dsimp [lam]; linarith
          rw [this, hq]; ring
        · have : lam = p := by dsimp [lam]; linarith
          rw [this, hq]; ring
      · have hd' : d = r - p := by
          have heq : (p - r) ^ 2 + 4 * q ^ 2 = (r - p) ^ 2 := by rw [hq]; ring
          change Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2) = r - p
          rw [heq, Real.sqrt_sq (sub_nonneg.mpr hpr'.le)]
        refine ⟨0, 1, by norm_num, ?_, ?_⟩
        · have : lam = r := by dsimp [lam]; linarith
          rw [this, hq]; ring
        · have : lam = r := by dsimp [lam]; linarith
          rw [this, hq]; ring
    · set nrm := Real.sqrt (q ^ 2 + (lam - p) ^ 2)
      have hnrm : 0 < nrm := Real.sqrt_pos.mpr (by have := sq_pos_of_ne_zero hq; positivity)
      have hnsq : nrm ^ 2 = q ^ 2 + (lam - p) ^ 2 := Real.sq_sqrt (by positivity)
      refine ⟨q / nrm, (lam - p) / nrm, ?_, ?_, ?_⟩
      · field_simp; linarith
      · field_simp; ring
      · field_simp; nlinarith
  rcases heig with ⟨ux, uy, hunit, he1, he2⟩
  let k₂inv : SL2 := ⟨!![ux, -uy; uy, ux], by simp [Matrix.det_fin_two]; linarith⟩
  have hk₂inv : k₂inv ∈ Ksub := by rw [mem_Ksub_iff]; simp [k₂inv]
  set h := g * k₂inv
  have hcol1 : h.mat 0 0 ^ 2 + h.mat 1 0 ^ 2 = lam := by
    have : h.mat 0 0 ^ 2 + h.mat 1 0 ^ 2 = ux * (p * ux + q * uy) + uy * (q * ux + r * uy) := by
      simp [h, k₂inv, p, q, r, P, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [this, he1, he2]; nlinarith
  have horth : h.mat 0 0 * h.mat 0 1 + h.mat 1 0 * h.mat 1 1 = 0 := by
    have : h.mat 0 0 * h.mat 0 1 + h.mat 1 0 * h.mat 1 1 =
        -uy * (p * ux + q * uy) + ux * (q * ux + r * uy) := by
      simp [h, k₂inv, p, q, r, P, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [this, he1, he2]; ring
  set s := (1 / 2 : ℝ) * Real.log lam
  have hs : 0 ≤ s := mul_nonneg (by norm_num) (Real.log_nonneg hlam1)
  have hiwT : iwT h = s := by simp [iwT, hcol1, s]
  have hiwX : iwX h = 0 := by simp [iwX, horth]
  have hfact : iwK h * diagSL s = h := by
    have := iwasawa_mul_eq h
    rw [hiwT, hiwX] at this
    have hu0 : unipSL 0 = 1 := SL2.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [unipSL])
    rwa [hu0, mul_one] at this
  refine ⟨⟨iwK h, iwK_mem_Ksub h⟩, ⟨k₂inv⁻¹, Ksub.inv_mem hk₂inv⟩, s, hs, ?_⟩
  change g = iwK h * diagSL s * k₂inv⁻¹
  rw [hfact]; simp [h, mul_assoc]

private lemma isMaximalCompact_Ksub : IsMaximalCompactSubgroup Ksub := by
  refine ⟨isCompact_Ksub, fun L hL hKL => le_antisymm (fun g hg => ?_) hKL⟩
  rcases cartan_decomp g with ⟨k₁, k₂, s, hs, rfl⟩
  by_cases hs0 : s = 0
  · subst hs0
    have hd0 : diagSL 0 = 1 := SL2.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL])
    rw [hd0, mul_one]; exact Ksub.mul_mem k₁.2 k₂.2
  · exfalso
    have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hdiag : diagSL s ∈ L := by
      have heq : diagSL s = k₁.1⁻¹ * (k₁.1 * diagSL s * k₂.1) * k₂.1⁻¹ := by group
      rw [heq]
      exact L.mul_mem (L.mul_mem (L.inv_mem (hKL k₁.2)) hg) (L.inv_mem (hKL k₂.2))
    have hpow : ∀ m : ℕ, diagSL ((m : ℝ) * s) ∈ L := by
      intro m; induction m with
      | zero =>
        have hd0 : diagSL 0 = 1 :=
          SL2.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL])
        simp [hd0, L.one_mem]
      | succ m ih =>
        have hadd : diagSL ((m + 1 : ℝ) * s) = diagSL ((m : ℝ) * s) * diagSL s := by
          apply SL2.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [diagSL, ← Real.exp_add] <;> ring_nf
        rw [Nat.cast_succ, hadd]; exact L.mul_mem ih hdiag
    have hcont : ContinuousOn (fun x : SL2 => x.mat 0 0) (L : Set SL2) :=
      (continuous_mat_entry 0 0).continuousOn
    rcases hL.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
    rcases exists_nat_gt ((max C 0 + 1) / s) with ⟨m, hm⟩
    have hms : max C 0 + 1 < (m : ℝ) * s := (div_lt_iff₀ hspos).mp hm
    have hbd := hC (diagSL ((m : ℝ) * s)) (hpow m)
    simp only [diagSL, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Matrix.of_apply,
      Matrix.cons_val_zero] at hbd
    linarith [Real.add_one_le_exp ((m : ℝ) * s), le_max_left C 0]

private lemma mem_k_iff_sl2 (X : sl2Alg) :
    thetaSL X = X ↔ ∀ t : ℝ, expSL (t • X) ∈ Ksub := by
  have hinv_exp : ∀ t : ℝ, adjM2 (expSL (t • X)).mat = NormedSpace.exp (t • (-X.1)) := by
    intro t
    have h1 : (expSL (t • X)).mat * (expSL (-t • X)).mat = 1 := by
      simpa [expSL_zero] using (congrArg SL2.mat (expSL_add_smul t (-t) X)).symm
    have hmul : adjM2 (expSL (t • X)).mat * ((expSL (t • X)).mat * (expSL (-t • X)).mat) =
        adjM2 (expSL (t • X)).mat := by rw [h1, mul_one]
    rw [← mul_assoc, adjM2_mul _ (expSL (t • X)).det_eq, one_mul] at hmul
    rw [← hmul]; change NormedSpace.exp (-t • X.1) = _; rw [smul_neg, neg_smul]
  constructor
  · intro h t
    have htr : X.1.transpose = -X.1 := by
      have h0 : -X.1.transpose = X.1 := congrArg Subtype.val h
      have := congrArg Neg.neg h0; simpa using this
    change (NormedSpace.exp (t • X.1)).transpose = adjM2 (expSL (t • X)).mat
    have htp : (NormedSpace.exp (t • X.1)).transpose = NormedSpace.exp ((t • X.1).transpose) :=
      (Matrix.exp_transpose (t • X.1)).symm
    rw [htp, Matrix.transpose_smul, htr, hinv_exp t]
  · intro h
    have hfun : ∀ t : ℝ, (NormedSpace.exp (t • X.1)).transpose = NormedSpace.exp (t • (-X.1)) :=
      fun t => (h t : (NormedSpace.exp (t • X.1)).transpose = _).trans (hinv_exp t)
    apply Subtype.ext; ext i j
    have hd1 := hasDerivAt_matrix_entry (hasDerivAt_exp_smul X.1) j i
    have hd2 := hasDerivAt_matrix_entry (hasDerivAt_exp_smul (-X.1)) i j
    have heq : (fun t : ℝ => NormedSpace.exp (t • X.1) j i) =
        fun t => NormedSpace.exp (t • (-X.1)) i j := by
      ext t; exact congrFun (congrFun (hfun t) i) j
    rw [heq] at hd1
    have hval : X.1 j i = -X.1 i j := hd1.unique hd2
    change -X.1 j i = X.1 i j; linarith

private def aSub : Submodule ℝ sl2Alg := Submodule.span ℝ {bH}

private def nSub : LieSubalgebra ℝ sl2Alg where
  toSubmodule := Submodule.span ℝ {bE}
  lie_mem' {X Y} hX hY := by
    change X ∈ Submodule.span ℝ {bE} at hX
    change Y ∈ Submodule.span ℝ {bE} at hY
    change ⁅X, Y⁆ ∈ Submodule.span ℝ {bE}
    rw [Submodule.mem_span_singleton] at hX hY ⊢
    rcases hX with ⟨a, rfl⟩; rcases hY with ⟨b, rfl⟩
    exact ⟨0, by simp⟩

private lemma expSL_smul_bH (t : ℝ) : expSL (t • bH) = diagSL t := by
  apply SL2.ext
  let f : ℝ → M2 := fun s => NormedSpace.exp (s • (t • bH).1) * (diagSL (-s * t)).mat
  have hf' : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have h1 := hasDerivAt_exp_smul_at (t • bH).1 s
    have h2 : HasDerivAt (fun u : ℝ => (diagSL (-u * t)).mat)
        ((diagSL (-s * t)).mat * (-(t • bH).1)) s := by
      have hd_neg : HasDerivAt (fun u : ℝ => -u * t) (-1 * t) s :=
        ((hasDerivAt_id s).neg).mul_const t
      have hd_pos : HasDerivAt (fun u : ℝ => -(-u * t)) (-(-1 * t)) s := hd_neg.neg
      have h00 : HasDerivAt (fun u : ℝ => Real.exp (-u * t))
          (Real.exp (-s * t) * (-t)) s := by
        have h := hd_neg.exp
        have he : Real.exp (-s * t) * (-1 * t) = Real.exp (-s * t) * (-t) := by ring
        rwa [he] at h
      have h11 : HasDerivAt (fun u : ℝ => Real.exp (-(-u * t)))
          (Real.exp (-(-s * t)) * t) s := by
        have h := hd_pos.exp
        have he : Real.exp (-(-s * t)) * (-(-1 * t)) = Real.exp (-(-s * t)) * t := by ring
        rwa [he] at h
      let mkD : ℝ × ℝ →ₗ[ℝ] M2 :=
        { toFun := fun p => !![p.1, 0; 0, p.2]
          map_add' := fun p q => by ext i j; fin_cases i <;> fin_cases j <;> simp
          map_smul' := fun c p => by ext i j; fin_cases i <;> fin_cases j <;> simp }
      have hpair : HasDerivAt (fun u : ℝ => mkD (Real.exp (-u * t), Real.exp (-(-u * t))))
          (mkD (Real.exp (-s * t) * (-t), Real.exp (-(-s * t)) * t)) s :=
        mkD.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (h00.prodMk h11)
      have hdeq : mkD (Real.exp (-s * t) * (-t), Real.exp (-(-s * t)) * t) =
          (diagSL (-s * t)).mat * (-(t • bH).1) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [mkD, diagSL, bH, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hdeq] at hpair
      exact hpair
    have hcomm : (t • bH).1 * (diagSL (-s * t)).mat = (diagSL (-s * t)).mat * (t • bH).1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagSL, bH, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hraw := h1.mul h2
    have hzeq : NormedSpace.exp (s • (t • bH).1) * (t • bH).1 * (diagSL (-s * t)).mat +
        NormedSpace.exp (s • (t • bH).1) * ((diagSL (-s * t)).mat * -(t • bH).1) = 0 := by
      rw [mul_assoc (NormedSpace.exp _), hcomm, mul_neg, ← mul_add, add_neg_cancel, mul_zero]
    rwa [hzeq] at hraw
  have h10 : f 1 = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf' s).differentiableAt) (fun s => (hf' s).deriv) 1 0
  have hf0 : f 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, NormedSpace.exp_zero, diagSL]
  have hmul : NormedSpace.exp ((1 : ℝ) • (t • bH).1) *
      ((diagSL (-1 * t)).mat * (diagSL t).mat) = 1 * (diagSL t).mat := by
    rw [← mul_assoc]; exact congrArg (· * (diagSL t).mat) (h10.trans hf0)
  have hcan : (diagSL (-1 * t)).mat * (diagSL t).mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  rw [hcan, one_smul, mul_one, one_mul] at hmul
  exact hmul

private lemma expSL_smul_bE (x : ℝ) : expSL (x • bE) = unipSL x := by
  apply SL2.ext
  let f : ℝ → M2 := fun s => NormedSpace.exp (s • (x • bE).1) * (unipSL (-s * x)).mat
  have hf' : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have h1 := hasDerivAt_exp_smul_at (x • bE).1 s
    have h2 : HasDerivAt (fun u : ℝ => (unipSL (-u * x)).mat) (-(x • bE).1) s := by
      let mkU : ℝ →ₗ[ℝ] M2 :=
        { toFun := fun y => !![0, y; 0, 0]
          map_add' := fun a b => by ext i j; fin_cases i <;> fin_cases j <;> simp
          map_smul' := fun c a => by ext i j; fin_cases i <;> fin_cases j <;> simp }
      have hd : HasDerivAt (fun u : ℝ => -u * x) (-1 * x) s :=
        ((hasDerivAt_id s).neg).mul_const x
      have hcomp : HasDerivAt (fun u : ℝ => (1 : M2) + mkU (-u * x)) (mkU (-1 * x)) s :=
        (mkU.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd).const_add (1 : M2)
      have hfn : (fun u : ℝ => (1 : M2) + mkU (-u * x)) = fun u => (unipSL (-u * x)).mat := by
        ext u i j; fin_cases i <;> fin_cases j <;> simp [mkU, unipSL]
      have hdeq : mkU (-1 * x) = -(x • bE).1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mkU, bE]
      rwa [hfn, hdeq] at hcomp
    have hnil : (x • bE).1 * (unipSL (-s * x)).mat = (x • bE).1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [bE, unipSL, Matrix.mul_apply, Fin.sum_univ_two]
    have hraw := h1.mul h2
    have hzeq : NormedSpace.exp (s • (x • bE).1) * (x • bE).1 * (unipSL (-s * x)).mat +
        NormedSpace.exp (s • (x • bE).1) * -(x • bE).1 = 0 := by
      rw [mul_assoc, hnil, mul_neg, add_neg_cancel]
    rwa [hzeq] at hraw
  have h10 : f 1 = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf' s).differentiableAt) (fun s => (hf' s).deriv) 1 0
  have hf0 : f 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, NormedSpace.exp_zero, unipSL]
  have hmul : NormedSpace.exp ((1 : ℝ) • (x • bE).1) *
      ((unipSL (-1 * x)).mat * (unipSL x).mat) = 1 * (unipSL x).mat := by
    rw [← mul_assoc]; exact congrArg (· * (unipSL x).mat) (h10.trans hf0)
  have hcan : (unipSL (-1 * x)).mat * (unipSL x).mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [unipSL, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hcan, one_smul, mul_one, one_mul] at hmul
  exact hmul

private def Nsub : Subgroup SL2 where
  carrier := {g : SL2 | g.mat 0 0 = 1 ∧ g.mat 1 0 = 0 ∧ g.mat 1 1 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha1, ha2, ha3⟩; rcases hb with ⟨hb1, hb2, hb3⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, ha2, ha3, hb1, hb2, hb3]
  inv_mem' {a} ha := by
    rcases ha with ⟨ha1, ha2, ha3⟩
    exact ⟨ha3, by simp [adjM2, ha2], ha1⟩

private lemma isClosed_Nsub : IsClosed (Nsub : Set SL2) := by
  have hc (i j : Fin 2) : Continuous (fun g : SL2 => g.mat i j) :=
    continuous_mat_entry i j
  exact (isClosed_eq (hc 0 0) continuous_const).inter
    ((isClosed_eq (hc 1 0) continuous_const).inter (isClosed_eq (hc 1 1) continuous_const))

private lemma Nsub_eq_unip (g : SL2) (hg : g ∈ Nsub) : g = unipSL (g.mat 0 1) := by
  apply SL2.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [unipSL, hg.1, hg.2.1, hg.2.2]

private def H0_sl2 : aSub := ⟨bH, Submodule.subset_span rfl⟩

private lemma aSub_eq_smul (X : aSub) : X = X.1.1 0 0 • H0_sl2 := by
  rcases Submodule.mem_span_singleton.mp X.2 with ⟨t, ht⟩
  have ht0 : X.1.1 0 0 = t := by rw [← ht]; simp [bH]
  apply Subtype.ext; rw [ht0, ← ht]; rfl

private lemma H0_regular_sl2 (α : Module.Dual ℝ aSub) (hα : IsRestrictedRoot aSub α) :
    α H0_sl2 ≠ 0 := by
  intro h0
  apply hα.1; ext X
  rw [aSub_eq_smul X, map_smul, h0, smul_zero]; rfl

private lemma nSub_eq_sl2 :
    nSub.toSubmodule = ⨆ (α : Module.Dual ℝ aSub) (_ : IsRestrictedRoot aSub α ∧ 0 < α H0_sl2),
      restrictedWeightSpace aSub α := by
  refine le_antisymm ?_ ?_
  · let αpos : Module.Dual ℝ aSub :=
      { toFun := fun X => 2 * X.1.1 0 0
        map_add' := fun X Y => by change 2 * (X.1.1 0 0 + Y.1.1 0 0) = _; ring
        map_smul' := fun c X => by change 2 * (c * X.1.1 0 0) = c * (2 * X.1.1 0 0); ring }
    have hbE_mem : bE ∈ restrictedWeightSpace aSub αpos := by
      intro X
      have hXeq := aSub_eq_smul X
      set t := X.1.1 0 0
      have hXval : (X : sl2Alg) = t • bH := congrArg Subtype.val hXeq
      have hαval : αpos X = 2 * t := rfl
      rw [hXval, hαval]
      apply Subtype.ext; ext i j
      change ((t • bH).1 * bE.1 - bE.1 * (t • bH).1) i j = (2 * t) * bE.1 i j
      (fin_cases i <;> fin_cases j <;> simp [bH, bE]); ring
    have hα_pos : 0 < αpos H0_sl2 := by change (0 : ℝ) < 2 * 1; norm_num
    have hroot : IsRestrictedRoot aSub αpos := by
      refine ⟨fun h => by have : αpos H0_sl2 = 0 := LinearMap.congr_fun h H0_sl2; linarith,
        fun hbot => ?_⟩
      have : bE = 0 := by simpa [hbot] using hbE_mem
      have := congrFun (congrFun (congrArg Subtype.val this) 0) 1; simp [bE] at this
    refine le_trans ?_ (le_iSup₂ αpos ⟨hroot, hα_pos⟩)
    change Submodule.span ℝ {bE} ≤ _
    rwa [Submodule.span_singleton_le_iff_mem]
  · refine iSup₂_le fun α ⟨_, hpos⟩ Y hY => ?_
    have hbr := congrArg Subtype.val (hY H0_sl2)
    set s := α H0_sl2
    have h00 : s * Y.1 0 0 = 0 := by
      have : (bH.1 * Y.1 - Y.1 * bH.1) 0 0 = s * Y.1 0 0 := congrFun (congrFun hbr 0) 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        at this
      simp [bH] at this
      exact mul_eq_zero.mpr this
    have h10 : (-2 - s) * Y.1 1 0 = 0 := by
      have : (bH.1 * Y.1 - Y.1 * bH.1) 1 0 = s * Y.1 1 0 := congrFun (congrFun hbr 1) 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        at this
      simp [bH] at this; linarith
    have ha : Y.1 0 0 = 0 := (mul_eq_zero.mp h00).resolve_left hpos.ne'
    have hc : Y.1 1 0 = 0 := (mul_eq_zero.mp h10).resolve_left (by linarith)
    have hd : Y.1 1 1 = 0 := by
      have : Y.1 0 0 + Y.1 1 1 = 0 := by
        simpa [Matrix.trace_fin_two] using (mem_sl2Alg_iff Y.1).mp Y.2
      linarith
    change Y ∈ Submodule.span ℝ {bE}
    rw [Submodule.mem_span_singleton]
    refine ⟨Y.1 0 1, Subtype.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [bE, ha, hc, hd]

private lemma aSub_normalizes_nSub (X : aSub) (Y : sl2Alg) (hY : Y ∈ nSub) :
    ⁅(X : sl2Alg), Y⁆ ∈ nSub := by
  change Y ∈ Submodule.span ℝ {bE} at hY
  change ⁅(X : sl2Alg), Y⁆ ∈ Submodule.span ℝ {bE}
  rw [Submodule.mem_span_singleton] at hY ⊢
  rcases hY with ⟨c, rfl⟩
  have hXval : (X : sl2Alg) = X.1.1 0 0 • bH := congrArg Subtype.val (aSub_eq_smul X)
  rw [hXval]
  refine ⟨2 * X.1.1 0 0 * c, Subtype.ext ?_⟩
  ext i j
  change (2 * X.1.1 0 0 * c) * bE.1 i j =
    ((X.1.1 0 0 • bH).1 * (c • bE).1 - (c • bE).1 * (X.1.1 0 0 • bH).1) i j
  fin_cases i <;> fin_cases j <;> (simp [bH, bE]; try ring)

private noncomputable def iwasawaHomeoSL : (Ksub × aSub × Nsub) ≃ₜ SL2 where
  toFun p := p.1.1 * expSL p.2.1.1 * p.2.2.1
  invFun g := (⟨iwK g, iwK_mem_Ksub g⟩, iwT g • H0_sl2, ⟨unipSL (iwX g), by simp [Nsub, unipSL]⟩)
  left_inv := by
    rintro ⟨⟨k, hk⟩, X, ⟨n, hn⟩⟩
    set t := X.1.1 0 0
    have hX : expSL X.1 = diagSL t := by
      have hXval : X.1 = t • bH := congrArg Subtype.val (aSub_eq_smul X)
      rw [hXval]; exact expSL_smul_bH t
    have hn' : n = unipSL (n.mat 0 1) := Nsub_eq_unip n hn
    set g := k * expSL X.1 * n
    have hg : g.mat = k.mat * (diagSL t).mat * (unipSL (n.mat 0 1)).mat := by
      change (k * expSL X.1 * n).mat = _; rw [hX, ← hn']; rfl
    rcases (mem_Ksub_iff k).mp hk with ⟨hk1, hk2⟩
    have hksq : k.mat 0 0 ^ 2 + k.mat 1 0 ^ 2 = 1 := by
      have := k.det_eq; rw [Matrix.det_fin_two, ← hk1, hk2] at this; linarith
    have hg00 : g.mat 0 0 = k.mat 0 0 * Real.exp t := by
      rw [hg]; simp [diagSL, unipSL, Matrix.mul_apply, Fin.sum_univ_two]
    have hg10 : g.mat 1 0 = k.mat 1 0 * Real.exp t := by
      rw [hg]; simp [diagSL, unipSL, Matrix.mul_apply, Fin.sum_univ_two]
    have hg01 : g.mat 0 1 = k.mat 0 0 * Real.exp t * n.mat 0 1 - k.mat 1 0 * Real.exp (-t) := by
      rw [hg]; simp [diagSL, unipSL, Matrix.mul_apply, Fin.sum_univ_two, hk2]; ring
    have hg11 : g.mat 1 1 = k.mat 1 0 * Real.exp t * n.mat 0 1 + k.mat 0 0 * Real.exp (-t) := by
      rw [hg]; simp [diagSL, unipSL, Matrix.mul_apply, Fin.sum_univ_two, ← hk1]
    have hcol : g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2 = Real.exp (2 * t) := by
      rw [hg00, hg10]
      calc (k.mat 0 0 * Real.exp t) ^ 2 + (k.mat 1 0 * Real.exp t) ^ 2
          = (k.mat 0 0 ^ 2 + k.mat 1 0 ^ 2) * (Real.exp t * Real.exp t) := by ring
        _ = Real.exp (2 * t) := by rw [hksq, one_mul, ← Real.exp_add]; ring_nf
    have hsqrt : Real.sqrt (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2) = Real.exp t := by
      rw [hcol, show 2 * t = t + t by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg t)]
    have hT : iwT g = t := by simp [iwT, hcol, Real.log_exp]
    have hX' : iwX g = n.mat 0 1 := by
      have hnum : g.mat 0 0 * g.mat 0 1 + g.mat 1 0 * g.mat 1 1 = Real.exp (2 * t) * n.mat 0 1 := by
        rw [hg00, hg10, hg01, hg11]
        calc _ = (k.mat 0 0 ^ 2 + k.mat 1 0 ^ 2) * (Real.exp t * Real.exp t) * n.mat 0 1 := by ring
          _ = Real.exp (2 * t) * n.mat 0 1 := by rw [hksq, one_mul, ← Real.exp_add]; ring_nf
      rw [iwX, hnum, hcol, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    have hK : iwK g = k := by
      have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      set r := Real.sqrt (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2)
      have hr : r = Real.exp t := hsqrt
      apply SL2.ext; ext i j
      fin_cases i <;> fin_cases j
      · change g.mat 0 0 / r = k.mat 0 0; rw [hg00, hr, mul_div_cancel_right₀ _ hne]
      · change -g.mat 1 0 / r = k.mat 0 1; rw [hg10, hr, hk2, neg_div, mul_div_cancel_right₀ _ hne]
      · change g.mat 1 0 / r = k.mat 1 0; rw [hg10, hr, mul_div_cancel_right₀ _ hne]
      · change g.mat 0 0 / r = k.mat 1 1; rw [hg00, hr, ← hk1, mul_div_cancel_right₀ _ hne]
    refine Prod.ext (Subtype.ext hK) (Prod.ext ?_ (Subtype.ext ?_))
    · change iwT g • H0_sl2 = X; rw [hT]; exact (aSub_eq_smul X).symm
    · change unipSL (iwX g) = n; rw [hX', ← hn']
  right_inv g := by
    change iwK g * expSL (iwT g • bH) * unipSL (iwX g) = g
    rw [expSL_smul_bH (iwT g)]
    exact iwasawa_mul_eq g
  continuous_toFun := by
    have hexpA : Continuous (fun X : aSub => expSL X.1) := by
      have heq : (fun X : aSub => expSL X.1) = fun X => diagSL (X.1.1 0 0) := by
        ext X : 1
        have hXval : X.1 = X.1.1 0 0 • bH := congrArg Subtype.val (aSub_eq_smul X)
        exact (congrArg expSL hXval).trans (expSL_smul_bH (X.1.1 0 0))
      have h00 : Continuous (fun X : aSub => X.1.1 0 0) := by
        have h1 : Continuous (fun A : M2 => A 0 0) := (contDiff_entry 0 0).continuous
        have h2 : Continuous (fun X : aSub => (X.1 : M2)) :=
          isInducing_sl2Alg.continuous.comp continuous_subtype_val
        exact h1.comp h2
      have hdiag : Continuous (fun t : ℝ => diagSL t) := by
        rw [isInducing_mat.continuous_iff]
        refine continuous_matrix fun i j => ?_
        fin_cases i <;> fin_cases j <;> dsimp [diagSL] <;> fun_prop
      rw [heq]; exact hdiag.comp h00
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (hexpA.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  continuous_invFun := by
    have hc (i j : Fin 2) : Continuous (fun g : SL2 => g.mat i j) :=
      continuous_mat_entry i j
    have hcol : Continuous (fun g : SL2 => g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2) := by fun_prop
    have hT : Continuous iwT :=
      continuous_const.mul (hcol.log fun g => (colNormSq_pos g).ne')
    have hX : Continuous iwX :=
      (((hc 0 0).mul (hc 0 1)).add ((hc 1 0).mul (hc 1 1))).div hcol fun g => (colNormSq_pos g).ne'
    have hK : Continuous iwK := by
      rw [isInducing_mat.continuous_iff]; refine continuous_matrix fun i j => ?_
      have hr : Continuous (fun g : SL2 => Real.sqrt (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2)) := hcol.sqrt
      have hrne : ∀ g : SL2, Real.sqrt (g.mat 0 0 ^ 2 + g.mat 1 0 ^ 2) ≠ 0 :=
        fun g => (Real.sqrt_pos.mpr (colNormSq_pos g)).ne'
      fin_cases i <;> fin_cases j <;> dsimp [iwK]
      · exact (hc 0 0).div hr hrne
      · exact (hc 1 0).neg.div hr hrne
      · exact (hc 1 0).div hr hrne
      · exact (hc 0 0).div hr hrne
    have hU : Continuous (fun g : SL2 => unipSL (iwX g)) := by
      rw [isInducing_mat.continuous_iff]; refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> dsimp [unipSL] <;> fun_prop
    exact (Continuous.subtype_mk hK _).prodMk
      ((hT.smul continuous_const).prodMk (Continuous.subtype_mk hU _))

private noncomputable def sl2Data : SemisimpleIwasawaData 3 SL2 where
  𝔤 := sl2Alg
  finrank_eq := finrank_sl2Alg
  expG := expSL
  smooth_expG := smooth_expSL
  expG_zero := expSL_zero
  expG_add_smul := expSL_add_smul
  expG_localHomeo := expSL_localHomeo
  Ad := AdSL
  Ad_mul := AdSL_mul
  Ad_expG_comm := AdSL_expSL_comm
  hasDerivAt_Ad := hasDerivAt_AdSL
  θ := thetaSL
  θ_involutive := thetaSL_involutive
  killing_pos := killing_pos_sl2
  K := Ksub
  isMaximalCompact_K := isMaximalCompact_Ksub
  mem_k_iff := mem_k_iff_sl2
  𝔞 := aSub
  𝔞_le_p := by
    intro X hX; rcases Submodule.mem_span_singleton.mp hX with ⟨t, rfl⟩
    apply Subtype.ext; ext i j
    change -(t • bH).1 j i = -(t • bH).1 i j
    fin_cases i <;> fin_cases j <;> simp [bH]
  𝔞_abelian := by
    intro X hX Y hY
    rcases Submodule.mem_span_singleton.mp hX with ⟨s, rfl⟩
    rcases Submodule.mem_span_singleton.mp hY with ⟨t, rfl⟩
    simp
  𝔞_maximal := by
    intro Z _ hcomm
    have hbr := congrArg Subtype.val (hcomm bH (Submodule.subset_span rfl))
    have hb : Z.1 0 1 = 0 := by
      have : (bH.1 * Z.1 - Z.1 * bH.1) 0 1 = 0 := congrFun (congrFun hbr 0) 1
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        at this
      simp [bH] at this; linarith
    have hc : Z.1 1 0 = 0 := by
      have : (bH.1 * Z.1 - Z.1 * bH.1) 1 0 = 0 := congrFun (congrFun hbr 1) 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        at this
      simp [bH] at this; linarith
    have hd : Z.1 1 1 = -Z.1 0 0 := by
      have : Z.1 0 0 + Z.1 1 1 = 0 := by simpa [Matrix.trace_fin_two] using (mem_sl2Alg_iff Z.1).mp Z.2
      linarith
    rw [aSub, Submodule.mem_span_singleton]
    refine ⟨Z.1 0 0, Subtype.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [bH, hb, hc, hd]
  expG_add_𝔞 := by
    intro X Y
    refine expSL_add_of_comm ?_
    rw [aSub_eq_smul X, aSub_eq_smul Y]
    exact (Commute.refl (bH : M2)).smul_left _ |>.smul_right _
  H₀ := H0_sl2
  H₀_regular := H0_regular_sl2
  𝔫 := nSub
  𝔫_eq := nSub_eq_sl2
  𝔞_normalizes_𝔫 := aSub_normalizes_nSub
  N := Nsub
  isClosed_N := isClosed_Nsub
  mem_𝔫_iff := by
    intro Y; constructor
    · intro hY t
      rcases Submodule.mem_span_singleton.mp hY with ⟨x, rfl⟩
      rw [smul_smul, expSL_smul_bE]; simp [Nsub, unipSL]
    · intro h
      have hd := hasDerivAt_exp_smul Y.1
      have ha : Y.1 0 0 = 0 := by
        have h1 := hasDerivAt_matrix_entry hd 0 0
        have heq : (fun t : ℝ => NormedSpace.exp (t • Y.1) 0 0) = fun _ => 1 :=
          funext fun t => (h t).1
        rw [heq] at h1; exact h1.unique (hasDerivAt_const 0 1)
      have hc : Y.1 1 0 = 0 := by
        have h1 := hasDerivAt_matrix_entry hd 1 0
        have heq : (fun t : ℝ => NormedSpace.exp (t • Y.1) 1 0) = fun _ => 0 :=
          funext fun t => (h t).2.1
        rw [heq] at h1; exact h1.unique (hasDerivAt_const 0 0)
      have hd' : Y.1 1 1 = 0 := by
        have : Y.1 0 0 + Y.1 1 1 = 0 := by simpa [Matrix.trace_fin_two] using (mem_sl2Alg_iff Y.1).mp Y.2
        linarith
      change Y ∈ Submodule.span ℝ {bE}
      rw [Submodule.mem_span_singleton]
      refine ⟨Y.1 0 1, Subtype.ext ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [bE, ha, hc, hd']
  A_normalizes_N := by
    intro X n hn
    rw [aSub_eq_smul X]
    have hexp : expSL (X.1.1 0 0 • H0_sl2).1 = diagSL (X.1.1 0 0) := expSL_smul_bH _
    rw [hexp, Nsub_eq_unip n hn]
    simp [Nsub, diagSL, unipSL, adjM2, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  iwasawaEquiv := iwasawaHomeoSL
  iwasawaEquiv_apply _ _ _ := rfl

private lemma sl2Data_rho_H0 : sl2Data.ρ H0_sl2 = 1 := by
  let hstab : ∀ Y ∈ nSub, ⁅(H0_sl2 : sl2Alg), Y⁆ ∈ nSub := sl2Data.𝔞_normalizes_𝔫 H0_sl2
  let e1 : nSub ≃ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun Y => fun _ => Y.1.1 0 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨v 0 • bE, Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩⟩
      left_inv := fun Y => by
        rcases Submodule.mem_span_singleton.mp Y.2 with ⟨x, hx⟩
        apply Subtype.ext
        change (Y.1.1 0 1) • bE = Y.1
        rw [← hx]
        have hx01 : (x • bE).1 0 1 = x := by simp [bE]
        rw [hx01]
      right_inv := fun v => by ext i; fin_cases i; simp [bE] }
  let b1 : Module.Basis (Fin 1) ℝ nSub := Module.Basis.ofEquivFun e1
  have hb0 : (b1 0).1 = bE := by
    simp [b1, Module.Basis.ofEquivFun, e1]
  have hact : restrictedAd nSub (H0_sl2 : sl2Alg) hstab (b1 0) = (2 : ℝ) • b1 0 := by
    apply Subtype.ext
    change ⁅(H0_sl2 : sl2Alg), (b1 0).1⁆ = (2 : ℝ) • (b1 0).1
    rw [hb0]
    apply Subtype.ext; ext i j
    change (bH.1 * bE.1 - bE.1 * bH.1) i j = (2 : ℝ) * bE.1 i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (simp [bH, bE]; try norm_num)
  change (1 / 2 : ℝ) * LinearMap.trace ℝ nSub (restrictedAd nSub (H0_sl2 : sl2Alg) hstab) = 1
  rw [LinearMap.trace_eq_matrix_trace ℝ b1, Matrix.trace, Fin.sum_univ_one, Matrix.diag,
    LinearMap.toMatrix_apply, hact, map_smul, b1.repr_self]
  simp

private lemma sl2Data_rho_projH (g : SL2) : sl2Data.ρ (sl2Data.projH g) = iwT g := by
  change sl2Data.ρ (iwT g • H0_sl2) = iwT g
  exact (sl2Data.ρ.map_smul (iwT g) H0_sl2).trans (by simp [sl2Data_rho_H0])

/-! #### Jacobian integral `∫_{k ∈ SO(2)} exp(-2 ρ(H(g k))) dμ_K = 1` -/

private noncomputable def rotK (θ : ℝ) : Ksub := ⟨rotSL θ, rotSL_mem_Ksub θ⟩

private lemma continuous_rotK : Continuous rotK := by
  refine Continuous.subtype_mk ?_ _
  rw [isInducing_mat.continuous_iff]; refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [rotSL] <;> fun_prop

private lemma rotK_add (α β : ℝ) : rotK (α + β) = rotK α * rotK β :=
  Subtype.ext (rotSL_add α β)

private lemma rotK_periodic : Function.Periodic rotK (2 * Real.pi) := by
  intro θ; apply Subtype.ext; apply SL2.ext; ext i j
  change (rotSL (θ + 2 * Real.pi)).mat i j = (rotSL θ).mat i j
  fin_cases i <;> fin_cases j <;> simp [rotSL, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma poisson_diag_integral (lam : ℝ) (hlam : 0 < lam) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (lam * Real.cos θ ^ 2 + lam⁻¹ * Real.sin θ ^ 2)⁻¹ = 2 * Real.pi := by
  let f : ℝ → ℝ := fun θ => (lam * Real.cos θ ^ 2 + lam⁻¹ * Real.sin θ ^ 2)⁻¹
  have hf_pos : ∀ θ : ℝ, 0 < lam * Real.cos θ ^ 2 + lam⁻¹ * Real.sin θ ^ 2 := by
    intro θ
    by_cases hc : Real.cos θ = 0
    · have hs : Real.sin θ ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq θ; rw [hc] at this; linarith
      rw [hc, hs]; simp; positivity
    · have : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hc; positivity
  have hf_cont : Continuous f := continuous_const.mul (by fun_prop) |>.add
    (continuous_const.mul (by fun_prop)) |>.inv₀ fun θ => (hf_pos θ).ne'
  have hf_per : Function.Periodic f Real.pi := by
    intro θ; simp [f, Real.cos_add_pi, Real.sin_add_pi]
  have hf_per2 : Function.Periodic f (2 * Real.pi) := by
    intro θ; rw [two_mul, ← add_assoc, hf_per, hf_per]
  -- Evaluate `∫_{-π/2}^{π/2} f = π` via antiderivative `arctan(lam⁻¹ * tan θ)`
  have hhalf_iv : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ = Real.pi := by
    let G : ℝ → ℝ := fun θ => Real.arctan (lam⁻¹ * Real.tan θ)
    have hlt : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
    have hderiv : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt G (f θ) θ := by
      intro θ hθ
      have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
      have hd := ((Real.hasDerivAt_tan hcos).const_mul lam⁻¹).arctan
      convert hd using 1
      dsimp [f]; rw [Real.tan_eq_sin_div_cos]
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp
    have hbot : Tendsto G (𝓝[>] (-(Real.pi / 2))) (𝓝 (-(Real.pi / 2))) := by
      have htan : Tendsto Real.tan (𝓝[>] (-(Real.pi / 2))) atBot := by
        have hneg0 : Tendsto (fun x : ℝ => -x) (𝓝[>] (-(Real.pi / 2))) (𝓝 (Real.pi / 2)) := by
          have hc : Tendsto (fun x : ℝ => -x) (𝓝 (-(Real.pi / 2))) (𝓝 (- -(Real.pi / 2))) :=
            continuous_neg.continuousAt
          rw [neg_neg] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        have h1 : Tendsto (fun x : ℝ => -x) (𝓝[>] (-(Real.pi / 2))) (𝓝[<] (Real.pi / 2)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg0 ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hx' : -(Real.pi / 2) < x := hx
          change -x < Real.pi / 2; linarith
        have h2 := Real.tendsto_tan_pi_div_two.comp h1
        have h3 : Tendsto (fun x : ℝ => -Real.tan (-x)) (𝓝[>] (-(Real.pi / 2))) atBot :=
          tendsto_neg_atTop_atBot.comp h2
        simpa [Real.tan_neg] using h3
      exact (Real.tendsto_arctan_atBot.comp
        (Tendsto.const_mul_atBot (inv_pos.mpr hlam) htan)).mono_right nhdsWithin_le_nhds
    have htop : Tendsto G (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.comp
        (Tendsto.const_mul_atTop (inv_pos.mpr hlam)
          Real.tendsto_tan_pi_div_two)).mono_right nhdsWithin_le_nhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hderiv
      (hf_cont.intervalIntegrable _ _) hbot htop
    linarith
  have hshift := hf_per2.intervalIntegral_add_eq 0 (-(Real.pi / 2))
  simp only [zero_add] at hshift
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 2 * Real.pi
  rw [hshift]
  have hmid : -(Real.pi / 2) + 2 * Real.pi = Real.pi / 2 + Real.pi := by ring
  rw [hmid, ← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
  have h2nd : ∫ θ in (Real.pi / 2)..(Real.pi / 2 + Real.pi), f θ = Real.pi := by
    have := hf_per.intervalIntegral_add_eq (-(Real.pi / 2)) (Real.pi / 2)
    have h1 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    rw [h1] at this; rw [← this, hhalf_iv]
  rw [hhalf_iv, h2nd]; ring

private noncomputable local instance instMeasSL2 : MeasurableSpace SL2 := borel SL2
private local instance instBorelSL2 : BorelSpace SL2 := ⟨rfl⟩
private noncomputable local instance instMeasK : MeasurableSpace Ksub := borel Ksub
private local instance instBorelK : BorelSpace Ksub := ⟨rfl⟩

private lemma jacobian_integral_sl2 (μ_K : Measure Ksub)
    [μ_K.IsHaarMeasure] [IsProbabilityMeasure μ_K] (g : SL2) :
    ∫ k : Ksub, Real.exp (-2 * iwT (g * k.1)) ∂μ_K = 1 := by
  have : CompactSpace Ksub := isCompact_iff_compactSpace.mp isCompact_Ksub
  let f : Ksub → ℝ := fun k => Real.exp (-2 * iwT (g * k.1))
  have hf_cont : Continuous f := by
    have hc (i j : Fin 2) : Continuous (fun k : Ksub => (g * k.1).mat i j) :=
      (continuous_mat_entry i j).comp (continuous_const.mul continuous_subtype_val)
    have hcol : Continuous (fun k : Ksub =>
        (g * k.1).mat 0 0 ^ 2 + (g * k.1).mat 1 0 ^ 2) :=
      ((hc 0 0).pow 2).add ((hc 1 0).pow 2)
    have hT : Continuous (fun k : Ksub => iwT (g * k.1)) :=
      continuous_const.mul (hcol.log fun k => (colNormSq_pos (g * k.1)).ne')
    exact Real.continuous_exp.comp (continuous_const.mul hT)
  have hf_rot : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (rotK θ) = 2 * Real.pi := by
    rcases cartan_decomp g with ⟨k₁, k₂, s, -, rfl⟩
    rcases (Ksub_eq_range_rotSL ▸ k₂.2 : k₂.1 ∈ range rotSL) with ⟨α, hα⟩
    have hval : ∀ θ : ℝ, f (rotK θ) =
        (Real.exp (2 * s) * Real.cos (α + θ) ^ 2 +
          (Real.exp (2 * s))⁻¹ * Real.sin (α + θ) ^ 2)⁻¹ := by
      intro θ
      have hlog : f (rotK θ) =
          ((k₁.1 * diagSL s * k₂.1 * (rotK θ).1).mat 0 0 ^ 2 +
            (k₁.1 * diagSL s * k₂.1 * (rotK θ).1).mat 1 0 ^ 2)⁻¹ := by
        set u : SL2 := k₁.1 * diagSL s * k₂.1 * (rotK θ).1
        set q : ℝ := u.mat 0 0 ^ 2 + u.mat 1 0 ^ 2
        change Real.exp (-2 * ((1 / 2 : ℝ) * Real.log q)) = q⁻¹
        have hq : 0 < q := colNormSq_pos u
        have hmul : -2 * ((1 / 2 : ℝ) * Real.log q) = -Real.log q := by ring
        rw [hmul, Real.exp_neg, Real.exp_log hq]
      rw [hlog]; congr 1
      have hk₂ : k₂.1 * (rotK θ).1 = rotSL (α + θ) := by
        change k₂.1 * rotSL θ = rotSL (α + θ); rw [← hα, rotSL_add]
      rw [mul_assoc (k₁.1 * diagSL s), hk₂]
      rcases (mem_Ksub_iff k₁.1).mp k₁.2 with ⟨hk1, hk2⟩
      have hksq : k₁.1.mat 0 0 ^ 2 + k₁.1.mat 1 0 ^ 2 = 1 := by
        have := k₁.1.det_eq; rw [Matrix.det_fin_two, ← hk1, hk2] at this; linarith
      have he2 : Real.exp s ^ 2 = Real.exp (2 * s) := by rw [sq, ← Real.exp_add]; ring_nf
      have hem2 : Real.exp (-s) ^ 2 = (Real.exp (2 * s))⁻¹ := by
        rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
      have h00 : (k₁.1 * diagSL s * rotSL (α + θ)).mat 0 0 =
          k₁.1.mat 0 0 * Real.exp s * Real.cos (α + θ) -
            k₁.1.mat 1 0 * Real.exp (-s) * Real.sin (α + θ) := by
        change ((k₁.1.mat * (diagSL s).mat) * (rotSL (α + θ)).mat) 0 0 = _
        simp [diagSL, rotSL, Matrix.mul_apply, Fin.sum_univ_two, hk2]; ring
      have h10 : (k₁.1 * diagSL s * rotSL (α + θ)).mat 1 0 =
          k₁.1.mat 1 0 * Real.exp s * Real.cos (α + θ) +
            k₁.1.mat 0 0 * Real.exp (-s) * Real.sin (α + θ) := by
        change ((k₁.1.mat * (diagSL s).mat) * (rotSL (α + θ)).mat) 1 0 = _
        simp [diagSL, rotSL, Matrix.mul_apply, Fin.sum_univ_two, ← hk1]
      calc ((k₁.1 * diagSL s * rotSL (α + θ)).mat 0 0 ^ 2 +
              (k₁.1 * diagSL s * rotSL (α + θ)).mat 1 0 ^ 2)
          = (k₁.1.mat 0 0 ^ 2 + k₁.1.mat 1 0 ^ 2) *
              (Real.exp s ^ 2 * Real.cos (α + θ) ^ 2 +
                Real.exp (-s) ^ 2 * Real.sin (α + θ) ^ 2) := by
              rw [h00, h10]; ring
        _ = Real.exp (2 * s) * Real.cos (α + θ) ^ 2 +
              (Real.exp (2 * s))⁻¹ * Real.sin (α + θ) ^ 2 := by
              rw [hksq, one_mul, he2, hem2]
    simp_rw [hval]
    let p : ℝ → ℝ := fun θ =>
      (Real.exp (2 * s) * Real.cos θ ^ 2 + (Real.exp (2 * s))⁻¹ * Real.sin θ ^ 2)⁻¹
    have hper : Function.Periodic p (2 * Real.pi) := fun θ => by
      simp [p, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hsh := hper.intervalIntegral_add_eq 0 α
    simp only [zero_add] at hsh
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), p (α + θ) = 2 * Real.pi
    simp_rw [add_comm α]
    rw [intervalIntegral.integral_comp_add_right p α, zero_add, add_comm (2 * Real.pi) α, ← hsh]
    exact poisson_diag_integral (Real.exp (2 * s)) (Real.exp_pos _)
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure ν :=
    ⟨by
      simp [ν]
      exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  have hpair_cont : Continuous (fun p : ℝ × Ksub => f (rotK p.1 * p.2)) :=
    hf_cont.comp ((continuous_rotK.comp continuous_fst).mul continuous_snd)
  have hpair_int : Integrable (fun p : ℝ × Ksub => f (rotK p.1 * p.2)) (ν.prod μ_K) := by
    rcases isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn with ⟨M, hM⟩
    refine (integrable_const M).mono' hpair_cont.aestronglyMeasurable
      (Eventually.of_forall fun p => hM _ (mem_univ _))
  have hlhs : ∫ θ : ℝ, (∫ k : Ksub, f (rotK θ * k) ∂μ_K) ∂ν =
      (2 * Real.pi) * ∫ k : Ksub, f k ∂μ_K := by
    have hinv : ∀ θ : ℝ, ∫ k : Ksub, f (rotK θ * k) ∂μ_K = ∫ k : Ksub, f k ∂μ_K :=
      fun θ => integral_mul_left_eq_self f (rotK θ)
    simp_rw [hinv]
    simp [ν, Real.pi_pos.le]
  have hrhs : ∫ k : Ksub, (∫ θ : ℝ, f (rotK θ * k) ∂ν) ∂μ_K = 2 * Real.pi := by
    have hconst : ∀ k : Ksub, ∫ θ : ℝ, f (rotK θ * k) ∂ν = 2 * Real.pi := by
      intro k
      rcases (Ksub_eq_range_rotSL ▸ k.2 : k.1 ∈ range rotSL) with ⟨α, hα⟩
      have hk : k = rotK α := Subtype.ext hα.symm
      have hfn : ∀ θ : ℝ, f (rotK θ * k) = f (rotK (θ + α)) := fun θ => by
        rw [hk, rotK_add]
      simp_rw [hfn]
      change ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), f (rotK (θ + α)) = 2 * Real.pi
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      let grot : ℝ → ℝ := fun θ => f (rotK θ)
      have hper : Function.Periodic grot (2 * Real.pi) := fun θ => by
        simp [grot, rotK_periodic θ]
      have hsh := hper.intervalIntegral_add_eq 0 α
      simp only [zero_add] at hsh
      change ∫ θ in (0 : ℝ)..(2 * Real.pi), grot (θ + α) = 2 * Real.pi
      rw [intervalIntegral.integral_comp_add_right grot α, zero_add,
        add_comm (2 * Real.pi) α, ← hsh]
      exact hf_rot
    simp_rw [hconst]; simp
  have hswap := integral_integral_swap (f := fun θ k => f (rotK θ * k)) hpair_int
  rw [hlhs, hrhs] at hswap
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpi (hswap.trans (mul_one _).symm)

private noncomputable local instance instTopDualA :
    TopologicalSpace (Module.Dual ℝ sl2Data.𝔞) :=
  moduleTopology ℝ (Module.Dual ℝ sl2Data.𝔞)

private local instance instModTopDualA :
    IsModuleTopology ℝ (Module.Dual ℝ sl2Data.𝔞) := ⟨rfl⟩

theorem refutation :
    ¬ (∀ (d : ℕ) (G : Type) [Group G] [MetricSpace G] [ProperSpace G]
        [IsTopologicalGroup G] [ConnectedSpace G] [NoncompactSpace G]
        [Finite (Subgroup.center G)]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ⊤ G]
        (_ : ∀ x y z : G, dist (x * y) (x * z) = dist y z)
        (D : SemisimpleIwasawaData d G)
        [MeasurableSpace G] [BorelSpace G] (μ_G : Measure G) [μ_G.IsHaarMeasure]
        [MeasurableSpace D.K] [BorelSpace D.K] (μ_K : Measure D.K)
        [μ_K.IsHaarMeasure] [IsProbabilityMeasure μ_K],
        ∃ C : ℝ, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ ε : ℝ, ε ∈ Set.Ioo 0 ε₀ →
            ∃ h : G → ℝ,
              IsRadial D.K h ∧
              (∀ g : G, (Metric.ball (1 : G) ε).indicator (1 : G → ℝ) g < h g) ∧
              Integrable h μ_G ∧
              (∫ g : G, |h g| ∂μ_G) ≤ C * (μ_G (Metric.ball (1 : G) ε)).toReal ∧
              IsSmoothMap (sphericalFourierTransform D μ_G μ_K h) ∧
              HasCompactSupportOnDual (sphericalFourierTransform D μ_G μ_K h)) := by
  intro hmain
  have : CompactSpace Ksub := isCompact_iff_compactSpace.mp isCompact_Ksub
  let K₀G : TopologicalSpace.PositiveCompacts SL2 :=
    { carrier := Metric.closedBall (1 : SL2) 1
      isCompact' := isCompact_closedBall (1 : SL2) 1
      interior_nonempty' :=
        ⟨1, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
          (Metric.mem_ball_self one_pos)⟩ }
  let μ_G : Measure SL2 := Measure.haarMeasure K₀G
  have hHaarG : μ_G.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₀G
  let K₀K : TopologicalSpace.PositiveCompacts Ksub := ⊤
  let μ_K : Measure Ksub := Measure.haarMeasure K₀K
  have hHaarK : μ_K.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₀K
  have hProbK : IsProbabilityMeasure μ_K :=
    ⟨by
      have hself : μ_K (K₀K : Set Ksub) = 1 := Measure.haarMeasure_self
      simpa [K₀K] using hself⟩
  rcases @hmain 3 SL2 _ _ _ _ _ _ _ _ _ dist_SL2_left_inv sl2Data
      instMeasSL2 instBorelSL2 μ_G hHaarG instMeasK instBorelK μ_K hHaarK hProbK with
    ⟨C, _, ε₀, hε₀, hex⟩
  set ε : ℝ := ε₀ / 2
  have hε : ε ∈ Ioo 0 ε₀ := ⟨half_pos hε₀, half_lt_self hε₀⟩
  rcases hex ε hε with ⟨h, -, hh_gt, hh_int, -, -, hh_cpt⟩
  have hh_pos : ∀ g : SL2, 0 < h g := fun g => by
    have h0 : (0 : ℝ) ≤ (Metric.ball (1 : SL2) ε).indicator (1 : SL2 → ℝ) g :=
      indicator_nonneg (fun _ _ => by norm_num) g
    linarith [hh_gt g]
  -- Extract a ray bound `R` from compact support of `ĥ` on `𝔞*` along `u ↦ u • ρ`
  let evH0 : Module.Dual ℝ sl2Data.𝔞 →ₗ[ℝ] ℝ :=
    { toFun := fun r => r H0_sl2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_cont : Continuous evH0 := IsModuleTopology.continuous_of_linearMap evH0
  let sphT : Module.Dual ℝ sl2Data.𝔞 → ℂ :=
    @sphericalFourierTransform 3 SL2 _ _ _ _ sl2Data instMeasSL2 μ_G instMeasK μ_K h
  have hcpt_img : IsCompact (evH0 '' tsupport sphT) := hh_cpt.image hev_cont
  rcases hcpt_img.isBounded.exists_norm_le with ⟨R, hR⟩
  have hvan : ∀ u : ℝ, R < u →
      (∫ g : SL2, (h g : ℂ) *
        (∫ k : Ksub,
          Complex.exp (((u : ℂ) * Complex.I - 1) * (iwT (g * k.1) : ℂ)) ∂μ_K) ∂μ_G) = 0 := by
    intro u hu
    have hnot : u • sl2Data.ρ ∉ tsupport sphT := by
      intro hmem
      have hbd := hR (evH0 (u • sl2Data.ρ)) (mem_image_of_mem evH0 hmem)
      have heval : evH0 (u • sl2Data.ρ) = u := by
        change u * sl2Data.ρ H0_sl2 = u; rw [sl2Data_rho_H0, mul_one]
      rw [heval, Real.norm_eq_abs] at hbd
      linarith [le_abs_self u]
    have h0 : sphT (u • sl2Data.ρ) = 0 := image_eq_zero_of_notMem_tsupport hnot
    rw [← h0]; symm
    change (∫ g : SL2, (h g : ℂ) *
        (∫ k : Ksub,
          Complex.exp (((u • sl2Data.ρ) (sl2Data.projH (g * k.1)) : ℂ) * Complex.I -
            (sl2Data.ρ (sl2Data.projH (g * k.1)) : ℂ)) ∂μ_K) ∂μ_G) = _
    congr 1; ext g; congr 1; congr 1; ext k; congr 1
    rw [LinearMap.smul_apply, smul_eq_mul, sl2Data_rho_projH]
    push_cast; ring
  have hψ_cont : Continuous (fun p : SL2 × Ksub => iwT (p.1 * p.2.1)) := by
    have hmul : Continuous (fun p : SL2 × Ksub => (p.1 * p.2.1).mat) :=
      continuous_mat.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
    have hc (i j : Fin 2) : Continuous (fun p : SL2 × Ksub => (p.1 * p.2.1).mat i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hmul)
    exact continuous_const.mul
      ((((hc 0 0).pow 2).add ((hc 1 0).pow 2)).log fun p => (colNormSq_pos _).ne')
  have : Nonempty SL2 := ⟨1⟩
  have : Nonempty Ksub := ⟨1⟩
  have : NeZero μ_G :=
    ⟨fun hz => (IsOpen.measure_pos μ_G isOpen_univ univ_nonempty).ne' (by simp [hz])⟩
  exact no_integrable_pos_with_vanishing_ray μ_G μ_K hψ_cont (jacobian_integral_sl2 μ_K)
    hh_pos hh_int hvan

end Mo434765Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434765.main) :=
  Mo434765Proof.refutation
