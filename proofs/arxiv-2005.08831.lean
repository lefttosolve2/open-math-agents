import OMAStatements.S_arxiv_2005_08831

open MeasureTheory Set OMA.S_arxiv_2005_08831
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08831.main := by
  intro d p q _ _ b _ s t hst hfinite
  have hdisjoint : Disjoint (Iio s) (Ico s t) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy.1) hx
  have hsplit : mixedPower p q b (Iio t) =
      mixedPower p q b (Iio s) + mixedPower p q b (Ioo s t) := by
    unfold mixedPower
    rw [restrict_Ioo_eq_restrict_Ico, ← lintegral_union measurableSet_Ico hdisjoint,
      Iio_union_Ico_eq_Iio hst.le]
  have hparts := ENNReal.add_ne_top.mp (hsplit ▸ hfinite)
  have hsum := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add hparts.1 hparts.2] at hsum
  constructor
  · linarith only [hsum]
  · rw [hsum]
    nlinarith only [mul_nonneg (ENNReal.toReal_nonneg (a := mixedPower p q b (Iio s)))
      (ENNReal.toReal_nonneg (a := mixedPower p q b (Ioo s t)))]
