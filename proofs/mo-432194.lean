import OMAStatements.S_mo_432194
import Mathlib

open MeasureTheory Filter Topology InformationTheory
open scoped ENNReal BoundedContinuousFunction

namespace OMA.MO432194
open OMA.S_mo_432194

lemma ereal_sub_eq (x : ℝ) {J : ℝ≥0∞} (h : J ≠ ⊤) :
    (x : EReal) - (J : EReal) = ((x - J.toReal : ℝ) : EReal) := by
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal h]

lemma ereal_sub_top (x : ℝ) : (x : EReal) - ((⊤ : ℝ≥0∞) : EReal) = ⊥ := by
  simp

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

lemma integrable_bdd (μ : Measure Ω) [IsFiniteMeasure μ] {h : Ω → ℝ} (hm : Measurable h) (C : ℝ)
    (hC : ∀ ω, |h ω| ≤ C) : Integrable h μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hC ω))

lemma bcf_abs_le (f : Ω →ᵇ ℝ) (ω : Ω) : |f ω| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ω

lemma integrable_exp_mul (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω →ᵇ ℝ) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * f ω)) μ := by
  refine integrable_bdd μ (by have := f.continuous.measurable; fun_prop) (Real.exp (|c| * ‖f‖))
    (fun ω => ?_)
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  calc c * f ω ≤ |c * f ω| := le_abs_self _
    _ = |c| * |f ω| := abs_mul _ _
    _ ≤ |c| * ‖f‖ := mul_le_mul_of_nonneg_left (bcf_abs_le f ω) (abs_nonneg _)

lemma integrable_exp_div (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω →ᵇ ℝ) (c ε : ℝ) :
    Integrable (fun ω => Real.exp (c * f ω / ε)) μ := by
  refine (integrable_exp_mul μ f (c / ε)).congr (Eventually.of_forall (fun ω => ?_))
  simp only
  congr 1; ring

/-- Gibbs / Jensen inequality for the tilted measure. -/
lemma gibbs (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    t * ∫ ω, f ω ∂(μ.tilted (fun ω => f ω / ε)) ≤
      ε * Real.log (∫ ω, Real.exp ((1 + t) * f ω / ε) ∂μ)
        - ε * Real.log (∫ ω, Real.exp (f ω / ε) ∂μ) := by
  have hfm : Measurable (fun ω => f ω) := f.continuous.measurable
  have hZint : Integrable (fun ω => Real.exp (f ω / ε)) μ := by
    simpa using integrable_exp_div μ f 1 ε
  have : IsProbabilityMeasure (μ.tilted (fun ω => f ω / ε)) := isProbabilityMeasure_tilted hZint
  set μs := μ.tilted (fun ω => f ω / ε) with hμs
  set m := ∫ ω, f ω ∂μs with hm
  have hZpos : 0 < ∫ ω, Real.exp (f ω / ε) ∂μ := integral_exp_pos hZint
  have hApos : 0 < ∫ ω, Real.exp ((1 + t) * f ω / ε) ∂μ :=
    integral_exp_pos (integrable_exp_div μ f (1 + t) ε)
  -- ∫ exp (t f / ε) dμs = A / Z
  have hratio : ∫ ω, Real.exp (t * f ω / ε) ∂μs =
      (∫ ω, Real.exp ((1 + t) * f ω / ε) ∂μ) / ∫ ω, Real.exp (f ω / ε) ∂μ := by
    rw [hμs, integral_exp_tilted]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall (fun ω => ?_)
    simp only [Pi.add_apply]
    congr 1; ring
  -- Jensen: ∫ exp (t f / ε) dμs ≥ exp (t m / ε)
  have hfint : Integrable (fun ω => f ω) μs :=
    integrable_bdd μs hfm ‖f‖ (bcf_abs_le f)
  have hjensen : Real.exp (t * m / ε) ≤ ∫ ω, Real.exp (t * f ω / ε) ∂μs := by
    set c := t * m / ε
    have hpt : ∀ ω, Real.exp c * (1 + (t / ε * f ω - c)) ≤ Real.exp (t * f ω / ε) := by
      intro ω
      have h1 := Real.add_one_le_exp (t / ε * f ω - c)
      have h2 : Real.exp (t * f ω / ε) = Real.exp c * Real.exp (t / ε * f ω - c) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2]
      have := Real.exp_pos c
      nlinarith
    have hint2 : Integrable (fun ω => Real.exp c * (1 + (t / ε * f ω - c))) μs := by
      apply Integrable.const_mul
      exact ((integrable_const 1).add ((hfint.const_mul (t / ε)).sub (integrable_const c)))
    have hint3 : Integrable (fun ω => Real.exp (t * f ω / ε)) μs := integrable_exp_div μs f t ε
    have hI : ∫ a, (1 + (t / ε * f a - c)) ∂μs = 1 + (t / ε * m - c) := by
      have h2 : Integrable (fun a => t / ε * f a - c) μs :=
        (hfint.const_mul _).sub (integrable_const _)
      rw [integral_add (integrable_const _) h2,
        integral_sub (hfint.const_mul _) (integrable_const _), integral_const_mul]
      simp [hm]
    calc Real.exp c = ∫ ω, Real.exp c * (1 + (t / ε * f ω - c)) ∂μs := by
          rw [integral_const_mul, hI]
          have : t / ε * m - c = 0 := by simp only [c]; ring
          rw [this]; ring
      _ ≤ ∫ ω, Real.exp (t * f ω / ε) ∂μs := integral_mono hint2 hint3 hpt
  rw [hratio] at hjensen
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp, Real.log_div hApos.ne' hZpos.ne'] at hlog
  have : t * m = ε * (t * m / ε) := by field_simp
  rw [this, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hlog hε.le


lemma opt_real {f : Ω → ℝ} {I : Ω → ℝ≥0∞} {ω₀ : Ω} (hopt : IsOpt f I ω₀) (h0 : I ω₀ ≠ ⊤)
    (ω : Ω) (hω : I ω ≠ ⊤) : f ω - (I ω).toReal ≤ f ω₀ - (I ω₀).toReal := by
  have h := hopt ω
  rw [ereal_sub_eq _ hω, ereal_sub_eq _ h0] at h
  exact_mod_cast h

lemma isOpt_of_ge {f : Ω → ℝ} {I : Ω → ℝ≥0∞} {ω₀ ω : Ω} (hopt : IsOpt f I ω₀) (h0 : I ω₀ ≠ ⊤)
    (hω : I ω ≠ ⊤) (h : f ω₀ - (I ω₀).toReal ≤ f ω - (I ω).toReal) : IsOpt f I ω := by
  intro ω'
  calc ((f ω' : EReal) - (I ω' : EReal)) ≤ (f ω₀ : EReal) - (I ω₀ : EReal) := hopt ω'
    _ = ((f ω₀ - (I ω₀).toReal : ℝ) : EReal) := ereal_sub_eq _ h0
    _ ≤ ((f ω - (I ω).toReal : ℝ) : EReal) := EReal.coe_le_coe_iff.2 h
    _ = (f ω : EReal) - (I ω : EReal) := (ereal_sub_eq _ hω).symm

lemma sup_le_of {I : Ω → ℝ≥0∞} (a : Ω → ℝ) (c : ℝ)
    (h : ∀ ω, I ω ≠ ⊤ → a ω - (I ω).toReal ≤ c) :
    (⨆ ω, ((a ω : EReal) - (I ω : EReal))) ≤ (c : EReal) := by
  apply iSup_le
  intro ω
  by_cases hω : I ω = ⊤
  · rw [hω, ereal_sub_top]; exact bot_le
  · rw [ereal_sub_eq _ hω]; exact_mod_cast h ω hω

/-- The Danskin-type gap estimate. -/
lemma gap (I : Ω → ℝ≥0∞) (hI : LowerSemicontinuous I) (hcpt : ∀ M : NNReal, IsCompact {ω | I ω ≤ M})
    (f : Ω →ᵇ ℝ) (g : Ω → ℝ) (hg : Continuous g) (hgB : ∀ ω, |g ω| ≤ ‖f‖) (ω₀ : Ω)
    (hopt : IsOpt f I ω₀) (h0 : I ω₀ ≠ ⊤) (hconst : ∀ ω, IsOpt f I ω → g ω = g ω₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s0 > 0, ∀ s, 0 < s → s < s0 → ∀ ω, I ω ≠ ⊤ →
      f ω - (I ω).toReal + s * g ω ≤ (f ω₀ - (I ω₀).toReal) + s * (g ω₀ + δ) := by
  set B := ‖f‖ with hBdef
  set Λ0 := f ω₀ - (I ω₀).toReal with hΛ0
  have hB0 : 0 ≤ B := norm_nonneg _
  have hfB := bcf_abs_le f
  have hΛB : Λ0 ≤ B := by
    have := (abs_le.1 (hfB ω₀)).2
    have := ENNReal.toReal_nonneg (a := I ω₀)
    linarith
  set M : NNReal := Real.toNNReal (3 * B - Λ0 + 1) with hMdef
  have hM : (M : ℝ) = 3 * B - Λ0 + 1 := Real.coe_toNNReal _ (by linarith)
  set K := {ω | I ω ≤ M} ∩ {ω | g ω₀ + δ ≤ g ω} with hKdef
  have hK : IsCompact K := (hcpt M).inter_right (isClosed_le continuous_const hg)
  have hIfin : ∀ ω ∈ K, I ω ≠ ⊤ := fun ω hω => ne_top_of_le_ne_top ENNReal.coe_ne_top hω.1
  obtain ⟨γ, hγ, hgapK⟩ : ∃ γ > 0, ∀ ω ∈ K, f ω - (I ω).toReal ≤ Λ0 - γ := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, one_pos, fun ω hω => ?_⟩
      rw [hKe] at hω; exact absurd hω (Set.notMem_empty ω)
    · set ψ : Ω → ℝ≥0∞ := fun ω => I ω + ENNReal.ofReal (B - f ω) with hψdef
      have hψ : LowerSemicontinuous ψ :=
        hI.add (Continuous.lowerSemicontinuous
          (ENNReal.continuous_ofReal.comp (continuous_const.sub f.continuous)))
      obtain ⟨ω1, hω1K, hmin⟩ :=
        LowerSemicontinuousOn.exists_isMinOn hKne hK (hψ.lowerSemicontinuousOn K)
      have hψeq : ∀ ω ∈ K, ψ ω = ENNReal.ofReal ((I ω).toReal + (B - f ω)) := by
        intro ω hω
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith [(abs_le.1 (hfB ω)).2]),
          ENNReal.ofReal_toReal (hIfin ω hω)]
      have hnotopt : f ω1 - (I ω1).toReal < Λ0 := by
        rcases lt_or_ge (f ω1 - (I ω1).toReal) Λ0 with h | h
        · exact h
        · exfalso
          have hopt1 := isOpt_of_ge hopt h0 (hIfin ω1 hω1K) h
          have e1 := hconst ω1 hopt1
          have e2 := hω1K.2
          simp only [Set.mem_ofPred_eq] at e2
          linarith
      refine ⟨Λ0 - (f ω1 - (I ω1).toReal), by linarith, fun ω hω => ?_⟩
      have hle := isMinOn_iff.1 hmin ω hω
      rw [hψeq ω hω, hψeq ω1 hω1K,
        ENNReal.ofReal_le_ofReal_iff (by linarith [(abs_le.1 (hfB ω)).2, ENNReal.toReal_nonneg (a := I ω)])] at hle
      linarith
  refine ⟨min (1/2) (γ / (2 * B + 1)), by positivity, fun s hs hs0 ω hω => ?_⟩
  have hs1 : s < 1/2 := lt_of_lt_of_le hs0 (min_le_left _ _)
  have hs2 : s < γ / (2 * B + 1) := lt_of_lt_of_le hs0 (min_le_right _ _)
  have hs2' : s * (2 * B + 1) < γ := by rwa [lt_div_iff₀ (by linarith)] at hs2
  have hopt' := opt_real hopt h0 ω hω
  have hgω := abs_le.1 (hgB ω)
  have hgω0 := abs_le.1 (hgB ω₀)
  have hfω := abs_le.1 (hfB ω)
  have k1 : 0 ≤ s * (B - g ω) := mul_nonneg hs.le (by linarith)
  have k2 : 0 ≤ s * (g ω₀ + B) := mul_nonneg hs.le (by linarith)
  have k3 : 0 ≤ s * δ := mul_nonneg hs.le hδ.le
  have k4 : 0 ≤ (1/2 - s) * B := mul_nonneg (by linarith) hB0
  by_cases hIM : I ω ≤ M
  · by_cases hgK : g ω₀ + δ ≤ g ω
    · have := hgapK ω ⟨hIM, hgK⟩
      nlinarith
    · rw [not_le] at hgK
      have k5 : s * g ω ≤ s * (g ω₀ + δ) := mul_le_mul_of_nonneg_left hgK.le hs.le
      linarith
  · rw [not_le] at hIM
    have hr : (M : ℝ) < (I ω).toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hω).2 hIM
      simpa using this
    rw [hM] at hr
    nlinarith


lemma phi_low (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    -‖f‖ ≤ ε * Real.log (∫ ω, Real.exp (f ω / ε) ∂μ) := by
  have hZint : Integrable (fun ω => Real.exp (f ω / ε)) μ := by
    simpa using integrable_exp_div μ f 1 ε
  have hle : Real.exp (-‖f‖ / ε) ≤ ∫ ω, Real.exp (f ω / ε) ∂μ := by
    calc Real.exp (-‖f‖ / ε) = ∫ ω, Real.exp (-‖f‖ / ε) ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) hZint (fun ω => Real.exp_le_exp.2
          (div_le_div_of_nonneg_right (by linarith [(abs_le.1 (bcf_abs_le f ω)).1]) hε.le))
  have h1 := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hε.le
  rwa [mul_div_cancel₀ _ hε.ne'] at h2

lemma kl_tilted (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ε * klDiv (μ.tilted (fun ω => f ω / ε)) μ =
      ENNReal.ofReal (∫ ω, f ω ∂(μ.tilted (fun ω => f ω / ε))
        - ε * Real.log (∫ ω, Real.exp (f ω / ε) ∂μ)) := by
  have hfm : Measurable (fun ω => f ω) := f.continuous.measurable
  have hZint : Integrable (fun ω => Real.exp (f ω / ε)) μ := by
    simpa using integrable_exp_div μ f 1 ε
  have : IsProbabilityMeasure (μ.tilted (fun ω => f ω / ε)) := isProbabilityMeasure_tilted hZint
  set μs := μ.tilted (fun ω => f ω / ε) with hμs
  set L := Real.log (∫ z, Real.exp (f z / ε) ∂μ) with hL
  have hac : μs ≪ μ := tilted_absolutelyContinuous μ _
  have hllr : llr μs μ =ᵐ[μs] fun ω => f ω / ε - L := by
    have h1 := llr_tilted_left (μ := μ) (ν := μ) Measure.AbsolutelyContinuous.rfl hZint
      (by fun_prop : AEMeasurable (fun ω => f ω / ε) μ)
    have h2 := llr_self μ
    refine hac.ae_le ?_
    filter_upwards [h1, h2] with ω e1 e2
    rw [e1, e2]; simp [hL]
  have hfint : Integrable (fun ω => f ω) μs := integrable_bdd μs hfm ‖f‖ (bcf_abs_le f)
  have hint0 : Integrable (fun ω => f ω / ε - L) μs :=
    (hfint.div_const ε).sub (integrable_const L)
  have hint : Integrable (llr μs μ) μs := hint0.congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hint, integral_congr_ae hllr,
    integral_sub (hfint.div_const ε) (integrable_const L), integral_div]
  simp only [probReal_univ, integral_const, smul_eq_mul, one_mul, add_sub_cancel_right]
  rw [← ENNReal.ofReal_mul hε.le]
  congr 1
  field_simp

theorem part1 (Ω : Type) [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ0 : ℝ → Measure Ω) (I : Ω → ℝ≥0∞) (hG : GoodLaplace μ0 I) (f : Ω →ᵇ ℝ) :
    ((∀ ω₀, IsOpt f I ω₀ → ClaimMean μ0 f ω₀ ∧ ClaimKL μ0 I f ω₀) ↔
      (∀ ω₁ ω₂, IsOpt f I ω₁ → IsOpt f I ω₂ → f ω₁ = f ω₂)) := by
  obtain ⟨hprob, hI, hcpt, hLap⟩ := hG
  unfold ClaimMean ClaimKL
  constructor
  · intro h ω₁ ω₂ h1 h2
    exact tendsto_nhds_unique (h ω₁ h1).1 (h ω₂ h2).1
  intro hconst ω₀ hopt
  have hfB := bcf_abs_le f
  have hL0 := hLap f
  have ev3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have h0 : I ω₀ ≠ ⊤ := by
    intro htop
    have hsup : (⨆ ω, ((f ω : EReal) - (I ω : EReal))) = ⊥ := by
      apply le_antisymm _ bot_le
      apply iSup_le; intro ω
      have := hopt ω
      rw [htop, ereal_sub_top] at this
      exact this
    rw [hsup] at hL0
    have ev1 := (tendsto_order.1 hL0).2 ((-‖f‖ - 1 : ℝ) : EReal) (EReal.bot_lt_coe _)
    obtain ⟨ε, h1, h2⟩ := (ev1.and ev3).exists
    have h1' : ε * Real.log (∫ ω, Real.exp (f ω / ε) ∂(μ0 ε)) < -‖f‖ - 1 := by exact_mod_cast h1
    linarith [phi_low (μ0 ε) f h2]
  have hsup0 : (⨆ ω, ((f ω : EReal) - (I ω : EReal))) = ((f ω₀ - (I ω₀).toReal : ℝ) : EReal) := by
    apply le_antisymm
    · apply iSup_le; intro ω; rw [← ereal_sub_eq _ h0]; exact hopt ω
    · rw [← ereal_sub_eq _ h0]; exact le_iSup (fun ω => ((f ω : EReal) - (I ω : EReal))) ω₀
  have hφlim : Tendsto (fun ε : ℝ => ε * Real.log (∫ ω, Real.exp (f ω / ε) ∂(μ0 ε))) (𝓝[>] 0)
      (𝓝 (f ω₀ - (I ω₀).toReal)) := by
    rw [hsup0] at hL0
    exact EReal.tendsto_coe.1 hL0
  have hLt : ∀ t : ℝ, Tendsto
      (fun ε : ℝ => ((ε * Real.log (∫ ω, Real.exp ((1 + t) * f ω / ε) ∂(μ0 ε)) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (⨆ ω, ((((1 + t) * f ω : ℝ) : EReal) - (I ω : EReal)))) := by
    intro t
    have := hLap ((1 + t) • f)
    simpa using this
  have hmlim : Tendsto (fun ε => ∫ ω, f ω ∂((μ0 ε).tilted (fun ω => f ω / ε))) (𝓝[>] 0)
      (𝓝 (f ω₀)) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      set δ := (f ω₀ - a) / 4 with hδ
      have hδpos : 0 < δ := by rw [hδ]; linarith
      obtain ⟨s0, hs0, hgap⟩ := gap I hI hcpt f (fun ω => - f ω) f.continuous.neg
        (fun ω => by rw [abs_neg]; exact hfB ω) ω₀ hopt h0
        (fun ω hω => by simp [hconst ω ω₀ hω hopt]) hδpos
      have hs : 0 < s0 / 2 := by positivity
      have hb := hgap (s0 / 2) hs (by linarith)
      have hsupb : (⨆ ω, ((((1 + -(s0/2)) * f ω : ℝ) : EReal) - (I ω : EReal))) ≤
          ((f ω₀ - (I ω₀).toReal + s0 / 2 * (-f ω₀ + δ) : ℝ) : EReal) := by
        apply sup_le_of
        intro ω hω
        have e : (1 + -(s0/2)) * f ω - (I ω).toReal = f ω - (I ω).toReal + s0 / 2 * (-f ω) := by ring
        rw [e]; exact hb ω hω
      have ev1 := (tendsto_order.1 (hLt (-(s0/2)))).2
        ((f ω₀ - (I ω₀).toReal + s0 / 2 * (-f ω₀ + δ) + s0 / 2 * δ : ℝ) : EReal)
        (lt_of_le_of_lt hsupb (EReal.coe_lt_coe_iff.2 (by nlinarith)))
      have ev2 := (tendsto_order.1 hφlim).1 (f ω₀ - (I ω₀).toReal - s0 / 2 * δ) (by nlinarith)
      filter_upwards [ev1, ev2, ev3] with ε h1 h2 h3
      have h1' : ε * Real.log (∫ ω, Real.exp ((1 + -(s0/2)) * f ω / ε) ∂(μ0 ε)) <
          f ω₀ - (I ω₀).toReal + s0 / 2 * (-f ω₀ + δ) + s0 / 2 * δ := by exact_mod_cast h1
      have hg := gibbs (μ0 ε) f h3 (-(s0/2))
      have k := mul_pos hs hδpos
      nlinarith
    · intro b hb
      set δ := (b - f ω₀) / 4 with hδ
      have hδpos : 0 < δ := by rw [hδ]; linarith
      obtain ⟨s0, hs0, hgap⟩ := gap I hI hcpt f (fun ω => f ω) f.continuous
        (fun ω => hfB ω) ω₀ hopt h0 (fun ω hω => hconst ω ω₀ hω hopt) hδpos
      have hs : 0 < s0 / 2 := by positivity
      have hb' := hgap (s0 / 2) hs (by linarith)
      have hsupb : (⨆ ω, ((((1 + s0/2) * f ω : ℝ) : EReal) - (I ω : EReal))) ≤
          ((f ω₀ - (I ω₀).toReal + s0 / 2 * (f ω₀ + δ) : ℝ) : EReal) := by
        apply sup_le_of
        intro ω hω
        have e : (1 + s0/2) * f ω - (I ω).toReal = f ω - (I ω).toReal + s0 / 2 * f ω := by ring
        rw [e]; exact hb' ω hω
      have ev1 := (tendsto_order.1 (hLt (s0/2))).2
        ((f ω₀ - (I ω₀).toReal + s0 / 2 * (f ω₀ + δ) + s0 / 2 * δ : ℝ) : EReal)
        (lt_of_le_of_lt hsupb (EReal.coe_lt_coe_iff.2 (by nlinarith)))
      have ev2 := (tendsto_order.1 hφlim).1 (f ω₀ - (I ω₀).toReal - s0 / 2 * δ) (by nlinarith)
      filter_upwards [ev1, ev2, ev3] with ε h1 h2 h3
      have h1' : ε * Real.log (∫ ω, Real.exp ((1 + s0/2) * f ω / ε) ∂(μ0 ε)) <
          f ω₀ - (I ω₀).toReal + s0 / 2 * (f ω₀ + δ) + s0 / 2 * δ := by exact_mod_cast h1
      have hg := gibbs (μ0 ε) f h3 (s0/2)
      have k := mul_pos hs hδpos
      nlinarith
  refine ⟨hmlim, ?_⟩
  have hlim2 : Tendsto (fun ε => ENNReal.ofReal (∫ ω, f ω ∂((μ0 ε).tilted (fun ω => f ω / ε))
      - ε * Real.log (∫ ω, Real.exp (f ω / ε) ∂(μ0 ε)))) (𝓝[>] 0) (𝓝 (I ω₀)) := by
    have h := hmlim.sub hφlim
    have e : f ω₀ - (f ω₀ - (I ω₀).toReal) = (I ω₀).toReal := by ring
    rw [e] at h
    have h' := ENNReal.tendsto_ofReal h
    rwa [ENNReal.ofReal_toReal h0] at h'
  refine hlim2.congr' ?_
  filter_upwards [ev3] with ε hε
  exact (kl_tilted (μ0 ε) f hε).symm


noncomputable def wB (ε : ℝ) : ℝ := Real.exp (-1 / ε)

noncomputable def μB (ε : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 / (1 + wB ε)) • Measure.dirac true +
    ENNReal.ofReal (wB ε / (1 + wB ε)) • Measure.dirac false

lemma wB_pos (ε : ℝ) : 0 < wB ε := Real.exp_pos _

instance μB_prob (ε : ℝ) : IsProbabilityMeasure (μB ε) := by
  constructor
  have h := wB_pos ε
  simp only [μB, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, div_self (by linarith),
    ENNReal.ofReal_one]

lemma integral_μB (ε : ℝ) (h : Bool → ℝ) :
    ∫ b, h b ∂(μB ε) = (h true + wB ε * h false) / (1 + wB ε) := by
  have hw := wB_pos ε
  rw [μB, integral_add_measure ((Integrable.of_finite (μ := Measure.dirac true)).smul_measure ENNReal.ofReal_ne_top)
    ((Integrable.of_finite (μ := Measure.dirac false)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  field_simp

lemma laplace_bound (x y ε : ℝ) (hε : 0 < ε) :
    |ε * Real.log ((Real.exp (x / ε) + wB ε * Real.exp ((y + 1) / ε)) / (1 + wB ε)) - max x y|
      ≤ ε * Real.log 2 := by
  have hw := wB_pos ε
  have hw1 : wB ε ≤ 1 := by
    rw [wB]; apply Real.exp_le_one_iff.2; rw [div_nonpos_iff]; right; constructor <;> linarith
  have hsplit : wB ε * Real.exp ((y + 1) / ε) = Real.exp (y / ε) := by
    rw [wB, ← Real.exp_add]; congr 1; field_simp; ring
  rw [hsplit]
  set M := max x y
  have hxM : Real.exp (x / ε) ≤ Real.exp (M / ε) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_left _ _) hε.le)
  have hyM : Real.exp (y / ε) ≤ Real.exp (M / ε) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_right _ _) hε.le)
  have hMle : Real.exp (M / ε) ≤ Real.exp (x / ε) + Real.exp (y / ε) := by
    rcases max_choice x y with h | h
    · rw [show M = x from h]; linarith [Real.exp_pos (y / ε)]
    · rw [show M = y from h]; linarith [Real.exp_pos (x / ε)]
  have hEpos : 0 < Real.exp (M / ε) := Real.exp_pos _
  have hS : 0 < (Real.exp (x / ε) + Real.exp (y / ε)) / (1 + wB ε) := by positivity
  rw [abs_le]
  constructor
  · -- lower bound
    have hlow : Real.exp (M / ε) / 2 ≤ (Real.exp (x / ε) + Real.exp (y / ε)) / (1 + wB ε) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have := Real.log_le_log (by positivity) hlow
    rw [Real.log_div hEpos.ne' (by norm_num), Real.log_exp] at this
    have h2 := mul_le_mul_of_nonneg_left this hε.le
    rw [mul_sub, mul_div_cancel₀ _ hε.ne'] at h2
    linarith
  · have hup : (Real.exp (x / ε) + Real.exp (y / ε)) / (1 + wB ε) ≤ 2 * Real.exp (M / ε) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have := Real.log_le_log hS hup
    rw [Real.log_mul (by norm_num) hEpos.ne', Real.log_exp] at this
    have h2 := mul_le_mul_of_nonneg_left this hε.le
    rw [mul_add, mul_div_cancel₀ _ hε.ne'] at h2
    linarith

noncomputable def IB : Bool → ℝ≥0∞ := fun b => if b then 0 else 1

lemma laplaceB (g : Bool →ᵇ ℝ) :
    Tendsto (fun ε : ℝ => ((ε * Real.log (∫ ω, Real.exp (g ω / ε) ∂(μB ε)) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (⨆ ω, ((g ω : EReal) - (IB ω : EReal)))) := by
  have hsup : (⨆ ω, ((g ω : EReal) - (IB ω : EReal))) =
      ((max (g true) (g false - 1) : ℝ) : EReal) := by
    rw [iSup_bool_eq, (EReal.coe_strictMono.monotone.map_max)]
    simp [IB]
  rw [hsup]
  apply EReal.tendsto_coe.2
  have hint : ∀ ε, ∫ ω, Real.exp (g ω / ε) ∂(μB ε) =
      (Real.exp (g true / ε) + wB ε * Real.exp (((g false - 1) + 1) / ε)) / (1 + wB ε) := by
    intro ε; rw [integral_μB]; simp
  simp_rw [hint]
  have h0 : Tendsto (fun ε : ℝ => ε * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε * Real.log 2) (𝓝 0) (𝓝 (0 * Real.log 2)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.norm_eq_abs]
  exact laplace_bound _ _ ε hε

noncomputable def fB : Bool →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun b => if b then 0 else 1) 1
    (by intro x y; cases x <;> cases y <;> simp [Real.dist_eq])

lemma goodB : GoodLaplace μB IB :=
  ⟨μB_prob, continuous_of_discreteTopology.lowerSemicontinuous,
    fun M => (Set.toFinite _).isCompact, laplaceB⟩

lemma optB (b : Bool) : IsOpt fB IB b := by
  have e : (1 : EReal) - 1 = 0 := by
    rw [← EReal.coe_one, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  intro ω'; cases ω' <;> cases b <;> simp [fB, IB, e]

lemma part2 : ¬ (∀ (Ω : Type) [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
      (μ0 : ℝ → Measure Ω) (I : Ω → ℝ≥0∞), GoodLaplace μ0 I →
        ∀ (f : Ω →ᵇ ℝ) (ω₀ : Ω), IsOpt f I ω₀ → ClaimMean μ0 f ω₀) := by
  intro H
  have h1 := H Bool μB IB goodB fB true (optB true)
  have h2 := H Bool μB IB goodB fB false (optB false)
  have := tendsto_nhds_unique h1 h2
  simp [fB] at this

lemma part3 : ¬ (∀ (Ω : Type) [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
      (μ0 : ℝ → Measure Ω) (I : Ω → ℝ≥0∞), GoodLaplace μ0 I →
        ∀ (f : Ω →ᵇ ℝ) (ω₀ : Ω), IsOpt f I ω₀ → ClaimKL μ0 I f ω₀) := by
  intro H
  have h1 := H Bool μB IB goodB fB true (optB true)
  have h2 := H Bool μB IB goodB fB false (optB false)
  have := tendsto_nhds_unique h1 h2
  simp [IB] at this

end OMA.MO432194

theorem OMA.solution : type_of% @OMA.S_mo_432194.main :=
  ⟨fun Ω _ _ _ μ0 I hG f => OMA.MO432194.part1 Ω μ0 I hG f, OMA.MO432194.part2,
    OMA.MO432194.part3⟩
