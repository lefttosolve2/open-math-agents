import OMAStatements.S_arxiv_2207_03926
import Mathlib

open OMA.S_arxiv_2207_03926
open MeasureTheory Set Filter Topology Real

namespace OMA.P_arxiv_2207_03926

lemma hasDeriv (x : ℝ) : HasDerivAt (fun x => -exp (-exp x)) (lgumbelPDF x) x := by
  have h1 : HasDerivAt (fun x => -exp x) (-exp x) x := (Real.hasDerivAt_exp x).fun_neg
  have h2 := h1.exp
  have h3 : HasDerivAt (fun x => -exp (-exp x)) (-(exp (-exp x) * -exp x)) x := h2.fun_neg
  have e : lgumbelPDF x = -(exp (-exp x) * -exp x) := by
    rw [lgumbelPDF, sub_eq_add_neg, Real.exp_add]; ring
  rw [e]; exact h3

lemma pdf_nonneg (x : ℝ) : 0 ≤ lgumbelPDF x := (Real.exp_pos _).le

lemma pdf_cont : Continuous lgumbelPDF := by
  unfold lgumbelPDF; fun_prop

lemma tendsto_bot : Tendsto (fun x => -exp (-exp x)) atBot (𝓝 (-1)) := by
  have h : Tendsto (fun x => -exp (-exp x)) atBot (𝓝 (-exp (-0))) :=
    ((Real.continuous_exp.tendsto _).comp Real.tendsto_exp_atBot.neg).neg
  simpa using h

lemma tendsto_top : Tendsto (fun x => -exp (-exp x)) atTop (𝓝 0) := by
  have h : Tendsto (fun x => exp (-exp x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop)
  simpa using h.neg

lemma int_Iic (b : ℝ) : IntegrableOn lgumbelPDF (Iic b) := by
  refine (integrableOn_exp_Iic b).mono' pdf_cont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pdf_nonneg x)]
  unfold lgumbelPDF
  exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos x])

lemma int_Ioi (a : ℝ) : IntegrableOn lgumbelPDF (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDeriv x) (fun x _ => pdf_nonneg x) tendsto_top

lemma integrable : Integrable lgumbelPDF := by
  have := (int_Iic 0).union (int_Ioi 0)
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma integral_Iic (b : ℝ) : ∫ x in Iic b, lgumbelPDF x = lgumbelCDF b := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => -exp (-exp x))
    (hasDeriv b).continuousAt.continuousWithinAt (fun x _ => hasDeriv x) (int_Iic b) tendsto_bot]
  simp [lgumbelCDF]; ring

lemma integral_Ioi (a : ℝ) : ∫ x in Ioi a, lgumbelPDF x = exp (-exp a) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := fun x => -exp (-exp x))
    (hasDeriv a).continuousAt.continuousWithinAt (fun x _ => hasDeriv x) (int_Ioi a) tendsto_top]
  simp

lemma meas_set (s : Set ℝ) (hs : MeasurableSet s) :
    lgumbel s = ENNReal.ofReal (∫ x in s, lgumbelPDF x) := by
  rw [lgumbel, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal integrable.integrableOn
    (Filter.Eventually.of_forall (fun x => pdf_nonneg x))]

lemma meas_Iic (b : ℝ) : lgumbel (Iic b) = ENNReal.ofReal (lgumbelCDF b) := by
  rw [meas_set _ measurableSet_Iic, integral_Iic]

lemma meas_Ici (a : ℝ) : lgumbel (Ici a) = ENNReal.ofReal (exp (-exp a)) := by
  rw [meas_set _ measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_Ioi]

lemma meas_univ : lgumbel univ = 1 := by
  rw [meas_set _ MeasurableSet.univ, setIntegral_univ]
  have h1 := integral_Iic 0
  have h2 := integral_Ioi 0
  have := setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi (int_Iic 0) (int_Ioi 0)
  rw [Iic_union_Ioi, setIntegral_univ, h1, h2] at this
  rw [this]; simp [lgumbelCDF]

lemma isProb : IsProbabilityMeasure lgumbel := ⟨meas_univ⟩

lemma map_exp : lgumbel.map Real.exp = ProbabilityTheory.expMeasure 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have := isProb
  have : IsFiniteMeasure (lgumbel.map Real.exp) := inferInstance
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  rw [Measure.map_apply Real.measurable_exp measurableSet_Iic]
  have hE : ProbabilityTheory.expMeasure 1 (Iic a) =
      ENNReal.ofReal (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) a) := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hE, ProbabilityTheory.cdf_expMeasure_eq one_pos]
  rcases le_or_gt a 0 with ha | ha
  · have : Real.exp ⁻¹' Iic a = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt ha (Real.exp_pos x)
    rw [this, measure_empty]
    split_ifs with h
    · have : a = 0 := le_antisymm ha h
      subst this; simp
    · simp
  · have : Real.exp ⁻¹' Iic a = Iic (Real.log a) := by
      ext x; simp only [mem_preimage, mem_Iic]
      exact (Real.le_log_iff_exp_le ha).symm
    rw [this, meas_Iic, if_pos ha.le, lgumbelCDF, Real.exp_log ha, one_mul]

end OMA.P_arxiv_2207_03926

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03926.main := by
  refine ⟨OMA.P_arxiv_2207_03926.isProb, OMA.P_arxiv_2207_03926.meas_Iic, OMA.P_arxiv_2207_03926.meas_Ici,
    OMA.P_arxiv_2207_03926.map_exp, fun x hx0 hx1 => ?_⟩
  have h1 : 0 < Real.log (1 / x) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩)
  rw [lgumbelCDF, Real.exp_log h1, Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub, neg_neg,
    Real.exp_log hx0]
