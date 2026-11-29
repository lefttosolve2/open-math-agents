import OMAStatements.S_arxiv_2403_19237

open MeasureTheory OMA.S_arxiv_2403_19237
open scoped ENNReal

private noncomputable def mix (a b c i j k : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • Measure.dirac i + ENNReal.ofReal b • Measure.dirac j + ENNReal.ofReal c • Measure.dirac k

private noncomputable def pLaw := mix (1/4) (3/20) (3/5) 2 5 7
private noncomputable def qLaw := mix (7/50) (6/25) (31/50) 0 4 7

private theorem expectation_mix (a b c i j k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (f : ℝ → ℝ) :
    expected (mix a b c i j k) f =
    a * max (f i) 0 + b * max (f j) 0 + c * max (f k) 0 := by
  simp [expected, mix, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
    ENNReal.toReal_add, ENNReal.mul_ne_top, ENNReal.toReal_ofReal, ha, hb, hc,
    ENNReal.toReal_ofReal']

private theorem mix_prob (a b c i j k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (total : a + b + c = 1) : IsProbabilityMeasure (mix a b c i j k) := by
  constructor
  simp [mix, Measure.add_apply, ← ENNReal.ofReal_add ha hb,
    ← ENNReal.ofReal_add (add_nonneg ha hb) hc, total]

private theorem p_prob : IsProbabilityMeasure pLaw :=
  mix_prob _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem q_prob : IsProbabilityMeasure qLaw :=
  mix_prob _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem different : pLaw ≠ qLaw := by
  intro eq
  have := congrArg (fun μ : Measure ℝ => μ ({2} : Set ℝ)) eq
  norm_num [pLaw, qLaw, mix, Measure.add_apply, Measure.dirac_apply'] at this

private theorem wrong_rate : accuracy pLaw qLaw nearest = 49173 / 100000 := by
  norm_num [accuracy, pLaw, qLaw, expectation_mix, nearest]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_19237.main) := by
  intro h
  obtain ⟨gain, best⟩ := h pLaw qLaw p_prob q_prob different
  have coin : accuracy pLaw qLaw (fun _ => 1/2) = 1/2 := by
    norm_num [accuracy, pLaw, qLaw, expectation_mix]
  have order := best (fun _ => 1/2) measurable_const (by intro t; constructor <;> norm_num)
  rw [wrong_rate] at gain order
  rw [coin] at order
  norm_num at order
