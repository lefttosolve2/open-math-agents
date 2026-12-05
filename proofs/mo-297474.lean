import OMAStatements.S_mo_297474
import Mathlib

namespace OMAHelper297474

open MeasureTheory Set
open scoped ENNReal

/-- The exponential series of a nonnegative real, summed in the extended nonnegative reals. -/
lemma exp_series_ofReal (t : ℝ) (ht : 0 ≤ t) :
    ∑' k : ℕ, ENNReal.ofReal (t ^ k / k.factorial) = ENNReal.ofReal (Real.exp t) := by
  have hs : HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  rw [← hs.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable).symm

/-- For a nonnegative a.e. measurable function the moment series is the integral of its
exponential (monotone convergence). -/
lemma momentSeries_eq (μ : Measure ℝ) (g : ℝ → ℝ) (hg : AEMeasurable g μ) (h0 : ∀ x, 0 ≤ g x) :
    OMA.S_mo_297474.momentSeries μ g = ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ := by
  unfold OMA.S_mo_297474.momentSeries
  rw [← lintegral_tsum]
  · exact lintegral_congr (fun x => exp_series_ofReal (g x) (h0 x))
  · intro k
    exact ((hg.pow_const k).div_const _).ennreal_ofReal

lemma aem_exp (μ : Measure ℝ) (h : ℝ → ℝ) (hh : AEMeasurable h μ) :
    AEMeasurable (fun x => ENNReal.ofReal (Real.exp (h x))) μ :=
  (Real.measurable_exp.comp_aemeasurable hh).ennreal_ofReal

/-- Membership in L^p for a finite positive exponent, as finiteness of an exponential integral. -/
lemma memLp_iff (μ : Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) (p : ℝ) (hp : 0 < p)
    (m : ℝ) (hm : 0 < m) :
    MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ ↔
      ∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) ∂μ < ⊤ := by
  have hmeas : AEStronglyMeasurable (fun x => m ^ f x) μ := by
    have : (fun x => m ^ f x) = fun x => Real.exp (Real.log m * f x) := by
      funext x; exact Real.rpow_def_of_pos hm _
    rw [this]
    exact (Real.measurable_exp.comp_aemeasurable (hf.const_mul _)).aestronglyMeasurable
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ x, ‖m ^ f x‖ₑ ^ (ENNReal.ofReal p).toReal
      = ENNReal.ofReal (Real.exp (p * Real.log m * f x)) := by
    intro x
    rw [ENNReal.toReal_ofReal hp.le, Real.enorm_of_nonneg (Real.rpow_nonneg hm.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hm.le _) hp.le,
      ← Real.rpow_mul hm.le, Real.rpow_def_of_pos hm]
    congr 2
    ring
  constructor
  · intro h
    have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hpt).1 h.2
    simpa only [key] using this
  · intro h
    refine ⟨hmeas, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hpt).2 ?_⟩
    simpa only [key] using h

lemma part1a (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ) (hf : AEMeasurable f μ)
    (p : ℝ) (hp : 0 < p) (m : ℝ) (hm : 0 < m) :
    MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ ↔
      OMA.S_mo_297474.momentSeries μ (fun x => max 0 (p * Real.log m * f x)) < ⊤ := by
  rw [memLp_iff μ f hf p hp m hm,
    momentSeries_eq μ (fun x => max 0 (p * Real.log m * f x))
      (aemeasurable_const.max (hf.const_mul _)) (fun x => le_max_left _ _)]
  constructor
  · intro h
    have hle : ∀ x, ENNReal.ofReal (Real.exp (max 0 (p * Real.log m * f x)))
        ≤ 1 + ENNReal.ofReal (Real.exp (p * Real.log m * f x)) := by
      intro x
      rcases le_total 0 (p * Real.log m * f x) with h0 | h0
      · rw [max_eq_right h0]; exact le_add_self
      · rw [max_eq_left h0]; simp
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (p * Real.log m * f x))) ∂μ
        ≤ ∫⁻ x, (1 + ENNReal.ofReal (Real.exp (p * Real.log m * f x))) ∂μ := lintegral_mono hle
      _ = ∫⁻ x, 1 ∂μ + ∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) ∂μ :=
          lintegral_add_left measurable_const _
      _ < ⊤ := by
          rw [lintegral_one]
          exact ENNReal.add_lt_top.2 ⟨measure_lt_top μ _, h⟩
  · intro h
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_max_right _ _))

lemma part1b (μ : Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) (p : ℝ) (hp : 0 < p) :
    (∀ m : ℝ, 0 < m → MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ) ↔
        ∀ c : ℝ, 0 < c → OMA.S_mo_297474.momentSeries μ (fun x => c * |f x|) < ⊤ := by
  have habs : AEMeasurable (fun x => |f x|) μ := continuous_abs.measurable.comp_aemeasurable hf
  constructor
  · intro h c hc
    rw [momentSeries_eq μ (fun x => c * |f x|) (habs.const_mul c) (fun x => by positivity)]
    have h1 := (memLp_iff μ f hf p hp _ (Real.exp_pos (c / p))).1 (h _ (Real.exp_pos _))
    have h2 := (memLp_iff μ f hf p hp _ (Real.exp_pos (-c / p))).1 (h _ (Real.exp_pos _))
    rw [Real.log_exp] at h1 h2
    have e1 : p * (c / p) = c := by field_simp
    have e2 : p * (-c / p) = -c := by field_simp
    rw [e1] at h1
    rw [e2] at h2
    have hle : ∀ x, ENNReal.ofReal (Real.exp (c * |f x|))
        ≤ ENNReal.ofReal (Real.exp (c * f x)) + ENNReal.ofReal (Real.exp (-c * f x)) := by
      intro x
      rcases le_total 0 (f x) with h0 | h0
      · rw [abs_of_nonneg h0]; exact le_self_add
      · rw [abs_of_nonpos h0]
        have : c * -f x = -c * f x := by ring
        rw [this]; exact le_add_self
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|)) ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (c * f x))
            + ENNReal.ofReal (Real.exp (-c * f x))) ∂μ := lintegral_mono hle
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (c * f x)) ∂μ
            + ∫⁻ x, ENNReal.ofReal (Real.exp (-c * f x)) ∂μ :=
          lintegral_add_left' (aem_exp μ _ (hf.const_mul c)) _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨h1, h2⟩
  · intro h m hm
    rw [memLp_iff μ f hf p hp m hm]
    have hc : 0 < |p * Real.log m| + 1 := by positivity
    have h3 := h _ hc
    rw [momentSeries_eq μ (fun x => (|p * Real.log m| + 1) * |f x|) (habs.const_mul _)
      (fun x => by positivity)] at h3
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h3
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    calc p * Real.log m * f x ≤ |p * Real.log m * f x| := le_abs_self _
      _ = |p * Real.log m| * |f x| := abs_mul _ _
      _ ≤ (|p * Real.log m| + 1) * |f x| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Membership in L^∞ is an almost everywhere bound. -/
lemma memLp_top_iff_bound (μ : Measure ℝ) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ) :
    MemLp g ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C := by
  constructor
  · intro h
    refine ⟨(eLpNormEssSup g μ).toReal, ?_⟩
    have hfin : eLpNormEssSup g μ ≠ ⊤ := by
      have := h.2.ne
      rwa [eLpNorm_exponent_top] at this
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
    have := ENNReal.toReal_mono hfin hx
    simpa using this
  · rintro ⟨C, hC⟩
    exact memLp_top_of_bound hg C hC

lemma part2 (μ : Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) (m : ℝ) (hm : 0 < m) :
    MemLp (fun x => m ^ f x) ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, Real.log m * f x ≤ C := by
  have hfun : (fun x => m ^ f x) = fun x => Real.exp (Real.log m * f x) := by
    funext x; exact Real.rpow_def_of_pos hm _
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (Real.log m * f x)) μ :=
    (Real.measurable_exp.comp_aemeasurable (hf.const_mul _)).aestronglyMeasurable
  rw [hfun, memLp_top_iff_bound μ _ hmeas]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Real.log (max C 1), ?_⟩
    filter_upwards [hC] with x hx
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le one_pos (le_max_right _ _))]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hx
    exact hx.trans (le_max_left _ _)
  · rintro ⟨C, hC⟩
    refine ⟨Real.exp C, ?_⟩
    filter_upwards [hC] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 hx

lemma part3 (μ : Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) :
    (∀ m : ℝ, 0 < m → MemLp (fun x => m ^ f x) ⊤ μ) ↔ MemLp f ⊤ μ := by
  rw [memLp_top_iff_bound μ f hf.aestronglyMeasurable]
  constructor
  · intro h
    obtain ⟨C1, hC1⟩ := (part2 μ f hf _ (Real.exp_pos 1)).1 (h _ (Real.exp_pos 1))
    obtain ⟨C2, hC2⟩ := (part2 μ f hf _ (Real.exp_pos (-1))).1 (h _ (Real.exp_pos (-1)))
    refine ⟨max C1 C2, ?_⟩
    filter_upwards [hC1, hC2] with x h1 h2
    rw [Real.log_exp] at h1 h2
    rw [Real.norm_eq_abs]
    apply abs_le.2
    constructor
    · have := le_max_right C1 C2; linarith
    · have := le_max_left C1 C2; linarith
  · rintro ⟨C, hC⟩ m hm
    rw [part2 μ f hf m hm]
    refine ⟨|Real.log m| * C, ?_⟩
    filter_upwards [hC] with x hx
    calc Real.log m * f x ≤ |Real.log m * f x| := le_abs_self _
      _ = |Real.log m| * |f x| := abs_mul _ _
      _ ≤ |Real.log m| * C :=
          mul_le_mul_of_nonneg_left (by rwa [Real.norm_eq_abs] at hx) (abs_nonneg _)

end OMAHelper297474

theorem OMA.solution : type_of% @OMA.S_mo_297474.main := by
  intro a b f μ hf
  haveI : MeasureTheory.IsFiniteMeasure μ :=
    ⟨by
      show (MeasureTheory.volume.restrict (Set.Ioo a b)) Set.univ < ⊤
      rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_Ioo_lt_top⟩
  exact ⟨fun p hp => ⟨fun m hm => OMAHelper297474.part1a μ f hf p hp m hm,
      OMAHelper297474.part1b μ f hf p hp⟩,
    fun m hm => OMAHelper297474.part2 μ f hf m hm, OMAHelper297474.part3 μ f hf⟩
