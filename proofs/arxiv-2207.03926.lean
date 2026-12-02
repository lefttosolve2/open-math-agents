import OMAStatements.S_arxiv_2207_03926
import Mathlib

open OMA.S_arxiv_2207_03926

namespace OMA.P_arxiv_2207_03926

open MeasureTheory Filter Topology Set

/-- Antiderivative of the density. -/
noncomputable def G (x : ℝ) : ℝ := -Real.exp (-Real.exp x)

theorem G_deriv (x : ℝ) : HasDerivAt G (lgumbelPDF x) x := by
  have h : HasDerivAt (fun y => -Real.exp (-Real.exp y))
      (-(Real.exp (-Real.exp x) * -Real.exp x)) x := ((Real.hasDerivAt_exp x).neg.exp).neg
  have e : -(Real.exp (-Real.exp x) * -Real.exp x) = lgumbelPDF x := by
    unfold lgumbelPDF; rw [Real.exp_sub, Real.exp_neg]; field_simp
  rw [e] at h
  exact h

theorem G_top : Tendsto G atTop (𝓝 0) := by
  unfold G
  have : Tendsto (fun x => Real.exp (-Real.exp x)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_exp_atTop
  simpa using this.neg

theorem G_bot : Tendsto G atBot (𝓝 (-1)) := by
  unfold G
  have h1 : Tendsto Real.exp atBot (𝓝 0) := Real.tendsto_exp_atBot
  have h2 : Tendsto (fun x => Real.exp (-Real.exp x)) atBot (𝓝 (Real.exp (-0))) :=
    (Real.continuous_exp.tendsto _).comp (h1.neg)
  simpa using h2.neg

theorem pdf_nonneg (x : ℝ) : 0 ≤ lgumbelPDF x := (Real.exp_pos _).le

theorem pdf_cont : Continuous lgumbelPDF := by unfold lgumbelPDF; fun_prop

theorem pdf_integrable : Integrable lgumbelPDF := by
  have h1 : IntegrableOn lgumbelPDF (Iic 0) := by
    refine (integrableOn_exp_Iic 0).mono' pdf_cont.aestronglyMeasurable.restrict ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (pdf_nonneg x)]
    unfold lgumbelPDF
    exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos x])
  have h2 : IntegrableOn lgumbelPDF (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => G_deriv x) (fun x _ => pdf_nonneg x) G_top
  have := h1.union h2
  rw [Iic_union_Ioi] at this
  exact integrableOn_univ.mp this

theorem lgumbel_set (s : Set ℝ) (hs : MeasurableSet s) :
    lgumbel s = ENNReal.ofReal (∫ x in s, lgumbelPDF x) := by
  unfold lgumbel
  rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal pdf_integrable.integrableOn
    (Eventually.of_forall fun x => pdf_nonneg x)]

theorem lgumbel_Iic (x : ℝ) : lgumbel (Iic x) = ENNReal.ofReal (lgumbelCDF x) := by
  rw [lgumbel_set _ measurableSet_Iic,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ => G_deriv y) pdf_integrable.integrableOn G_bot]
  unfold G lgumbelCDF
  congr 1
  ring

theorem lgumbel_Ici (x : ℝ) : lgumbel (Ici x) = ENNReal.ofReal (Real.exp (-Real.exp x)) := by
  rw [lgumbel_set _ measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => G_deriv y) pdf_integrable.integrableOn G_top]
  unfold G
  congr 1
  ring

theorem lgumbel_prob : IsProbabilityMeasure lgumbel := by
  constructor
  rw [lgumbel_set _ MeasurableSet.univ, setIntegral_univ,
    integral_of_hasDerivAt_of_tendsto (fun y => G_deriv y) pdf_integrable G_bot G_top]
  norm_num

end OMA.P_arxiv_2207_03926

open OMA.P_arxiv_2207_03926 MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03926.main := by
  haveI := lgumbel_prob
  refine ⟨lgumbel_prob, lgumbel_Iic, lgumbel_Ici, ?_, ?_⟩
  · haveI : IsProbabilityMeasure (lgumbel.map Real.exp) :=
      Measure.isProbabilityMeasure_map Real.measurable_exp.aemeasurable
    haveI := isProbabilityMeasure_expMeasure (r := 1) one_pos
    apply MeasureTheory.Measure.eq_of_cdf
    ext x
    rw [cdf_expMeasure_eq one_pos, cdf_eq_real, measureReal_def,
      Measure.map_apply Real.measurable_exp measurableSet_Iic]
    split_ifs with hx
    · rcases eq_or_lt_of_le hx with h0 | hpos
      · subst h0
        have : Real.exp ⁻¹' Iic 0 = ∅ := by
          ext y; simp [(Real.exp_pos y).not_ge]
        rw [this]; simp
      · have : Real.exp ⁻¹' Iic x = Iic (Real.log x) := by
          ext y
          simp only [mem_preimage, mem_Iic]
          exact (Real.le_log_iff_exp_le hpos).symm
        rw [this, lgumbel_Iic, lgumbelCDF, Real.exp_log hpos, ENNReal.toReal_ofReal]
        · ring_nf
        · rw [sub_nonneg, Real.exp_le_one_iff]; linarith
    · have : Real.exp ⁻¹' Iic x = ∅ := by
        ext y; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (by linarith) (Real.exp_pos y).le
      rw [this]; simp
  · intro x hx0 hx1
    have hl : 0 < Real.log (1 / x) := by
      rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg hx0 hx1
    unfold lgumbelCDF
    rw [Real.exp_log hl, one_div, Real.log_inv, neg_neg, Real.exp_log hx0]
