import OMAStatements.S_arxiv_2403_19237
import Mathlib
open OMA.S_arxiv_2403_19237 MeasureTheory
private noncomputable def q : Measure ℝ := ENNReal.ofReal (1/2) • (Measure.dirac 0 + Measure.dirac 1)
private lemma ed (f : ℝ → ℝ) : expected (Measure.dirac 0) f = max (f 0) 0 := by simp [expected, lintegral_dirac, ENNReal.toReal_ofReal']
private lemma eq' (f : ℝ → ℝ) : expected q f = (1/2) * (max (f 0) 0 + max (f 1) 0) := by
  simp only [expected, q, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal']
  norm_num
private noncomputable def alt : Rule := fun t => if t.2.1 = 0 then 1 else 0
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_19237.main) := by
  intro h
  have hq : IsProbabilityMeasure q := by
    constructor
    norm_num [q, Measure.smul_apply, smul_eq_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
  have hn : Measure.dirac (0:ℝ) ≠ q := by
    intro he
    have he' := congrArg (fun μ : Measure ℝ => μ ({1} : Set ℝ)) he
    norm_num [q, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply] at he'
  have hm : Measurable alt := Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const) measurable_const measurable_const
  have hr : ∀ t, alt t ∈ Set.Icc 0 1 := by intro t; unfold alt; split <;> norm_num
  have hi := (h _ _ (inferInstance : IsProbabilityMeasure (Measure.dirac (0:ℝ))) hq hn).2 alt hm hr
  norm_num [accuracy, ed, eq', alt, nearest, abs_of_nonpos, max_def] at hi