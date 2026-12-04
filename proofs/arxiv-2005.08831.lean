import OMAStatements.S_arxiv_2005_08831

namespace OMA.P_arxiv_2005_08831

open OMA.S_arxiv_2005_08831
open MeasureTheory Set
open scoped ENNReal

private lemma mixedPower_Iio_eq_add {d : ℕ} (p q : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {s t : ℝ} (hst : s < t) :
    mixedPower p q b (Iio t) = mixedPower p q b (Iio s) + mixedPower p q b (Ioo s t) := by
  unfold mixedPower
  have hunion : Iio t = Iio s ∪ Ici s ∩ Iio t := by
    ext u
    simp only [mem_Iio, mem_union, mem_inter_iff, mem_Ici]
    constructor
    · intro hut
      by_cases hus : u < s
      · exact Or.inl hus
      · exact Or.inr ⟨not_lt.mp hus, hut⟩
    · rintro (hus | ⟨_, hut⟩)
      · exact lt_trans hus hst
      · exact hut
  have hdisj : Disjoint (Iio s) (Ici s ∩ Iio t) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    exact not_le_of_gt (mem_Iio.mp hu1) (mem_Ici.mp hu2.1)
  have hmeas : MeasurableSet (Ici s ∩ Iio t) := measurableSet_Ici.inter measurableSet_Iio
  have hico : Ici s ∩ Iio t = Ico s t := rfl
  rw [hunion, lintegral_union hmeas hdisj, hico,
    Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]

theorem solution : type_of% @OMA.S_arxiv_2005_08831.main := by
  intro d p q _ _ b _ s t hst hfin
  have hadd := mixedPower_Iio_eq_add p q b hst
  have hfin_s : mixedPower p q b (Iio s) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hadd
    exact hfin hadd
  have hfin_oo : mixedPower p q b (Ioo s t) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hadd
    exact hfin hadd
  have hreal : (mixedPower p q b (Iio t)).toReal =
      (mixedPower p q b (Iio s)).toReal + (mixedPower p q b (Ioo s t)).toReal := by
    rw [hadd, ENNReal.toReal_add hfin_s hfin_oo]
  have hdiff : (mixedPower p q b (Ioo s t)).toReal =
      (mixedPower p q b (Iio t)).toReal - (mixedPower p q b (Iio s)).toReal := by
    linarith
  refine ⟨hdiff, ?_⟩
  have ha : 0 ≤ (mixedPower p q b (Iio s)).toReal := ENNReal.toReal_nonneg
  have hc : 0 ≤ (mixedPower p q b (Ioo s t)).toReal := ENNReal.toReal_nonneg
  nlinarith

end OMA.P_arxiv_2005_08831

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08831.main :=
  OMA.P_arxiv_2005_08831.solution
