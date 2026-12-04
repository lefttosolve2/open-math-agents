import OMAStatements.S_arxiv_2005_08831

open MeasureTheory Set OMA.S_arxiv_2005_08831
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08831.main := by
  intro d p q _ _ b _ s t hst ht
  let F : ℝ → ℝ≥0∞ := fun u => (∫⁻ x, (ENNReal.ofReal ‖b u x‖) ^ p) ^ (q / p)
  have hsplit : Iio s ∪ Ico s t = Iio t := by
    ext u
    simp only [mem_union, mem_Iio, mem_Ico]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      by_cases hu : u < s
      · exact Or.inl hu
      · exact Or.inr ⟨le_of_not_gt hu, h⟩
  have hd : Disjoint (Iio s) (Ico s t) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₂.1) h₁
  have hnull : (∫⁻ u in Ico s t, F u) = ∫⁻ u in Ioo s t, F u := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
  have hsum : mixedPower p q b (Iio s) + mixedPower p q b (Ioo s t) =
      mixedPower p q b (Iio t) := by
    change (∫⁻ u in Iio s, F u) + (∫⁻ u in Ioo s t, F u) = ∫⁻ u in Iio t, F u
    rw [← hnull, ← lintegral_union measurableSet_Ico hd, hsplit]
  have hfinite := ENNReal.add_ne_top.mp (hsum ▸ ht)
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfinite.1 hfinite.2] at hr
  constructor
  · linarith
  · have hs : 0 ≤ (mixedPower p q b (Iio s)).toReal := ENNReal.toReal_nonneg
    have hs' : 0 ≤ (mixedPower p q b (Ioo s t)).toReal := ENNReal.toReal_nonneg
    rw [← hr]
    nlinarith
