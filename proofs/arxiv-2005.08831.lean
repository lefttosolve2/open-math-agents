import OMAStatements.S_arxiv_2005_08831

-- Problem: arxiv-2005.08831
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08831.main := by
  intro d p q hq hqp b hb s t hst hfin
  have key : ∀ g : ℝ → ENNReal, (∫⁻ u in Set.Iio t, g u) ≠ ⊤ →
      (∫⁻ u in Set.Ioo s t, g u).toReal =
        (∫⁻ u in Set.Iio t, g u).toReal - (∫⁻ u in Set.Iio s, g u).toReal ∧
      (∫⁻ u in Set.Ioo s t, g u).toReal ^ 2 ≤
        (∫⁻ u in Set.Iio t, g u).toReal ^ 2 - (∫⁻ u in Set.Iio s, g u).toReal ^ 2 := by
    intro g hg
    have hsplit : ∫⁻ u in Set.Iio t, g u =
        (∫⁻ u in Set.Iio s, g u) + ∫⁻ u in Set.Ioo s t, g u := by
      have h1 : Set.Iio t = Set.Iio s ∪ Set.Ico s t := (Set.Iio_union_Ico_eq_Iio hst.le).symm
      have hdisj : Disjoint (Set.Iio s) (Set.Ico s t) :=
        Set.disjoint_left.mpr (fun x hx hx' => not_lt.mpr hx'.1 hx)
      rw [h1, MeasureTheory.lintegral_union measurableSet_Ico hdisj]
      congr 1
      exact MeasureTheory.setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ico.symm
    have hC : ∫⁻ u in Set.Iio s, g u ≠ ⊤ := by
      refine ne_top_of_le_ne_top hg ?_
      rw [hsplit]
      exact le_self_add
    have hA : ∫⁻ u in Set.Ioo s t, g u ≠ ⊤ := by
      refine ne_top_of_le_ne_top hg ?_
      rw [hsplit]
      exact le_add_self
    have hreal : (∫⁻ u in Set.Iio t, g u).toReal =
        (∫⁻ u in Set.Iio s, g u).toReal + (∫⁻ u in Set.Ioo s t, g u).toReal := by
      rw [hsplit, ENNReal.toReal_add hC hA]
    have hA0 : 0 ≤ (∫⁻ u in Set.Ioo s t, g u).toReal := ENNReal.toReal_nonneg
    have hC0 : 0 ≤ (∫⁻ u in Set.Iio s, g u).toReal := ENNReal.toReal_nonneg
    constructor
    · linarith
    · rw [hreal]
      nlinarith [mul_nonneg hA0 hC0]
  exact key _ hfin
