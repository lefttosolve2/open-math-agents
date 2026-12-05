import OMAStatements.S_arxiv_2005_08831
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08831.main := by
  intro d p q _ _ b _ s t hst hfin
  -- additivity over Iio t = Iio s ∪ Ico s t
  have hdisj : Disjoint (Iio s) (Ico s t) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd (Set.mem_Iio.mp hx) (not_lt.mpr (Set.mem_Ico.mp hx').1)
  have hsplit : OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t) =
      OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s) +
        OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t) := by
    unfold OMA.S_arxiv_2005_08831.mixedPower
    rw [← Set.Iio_union_Ico_eq_Iio hst.le, lintegral_union measurableSet_Ico hdisj,
      setLIntegral_congr (Ioo_ae_eq_Ico (μ := volume) (a := s) (b := t))]
  rw [hsplit] at hfin
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp hfin
  have hB : (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio t)).toReal =
      (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s)).toReal +
        (OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t)).toReal := by
    rw [hsplit, ENNReal.toReal_add h1 h2]
  have ha : 0 ≤ (OMA.S_arxiv_2005_08831.mixedPower p q b (Iio s)).toReal :=
    ENNReal.toReal_nonneg
  have hc : 0 ≤ (OMA.S_arxiv_2005_08831.mixedPower p q b (Ioo s t)).toReal :=
    ENNReal.toReal_nonneg
  refine ⟨by linarith, ?_⟩
  rw [hB]
  nlinarith [mul_nonneg ha hc]
