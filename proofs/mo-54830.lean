import OMAStatements.S_mo_54830

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_54830.main := by
  intro n a b α β ha hb hα hβ
  let instBeta (j : Fin n) : IsProbabilityMeasure (betaMeasure (α j) (β j)) :=
    isProbabilityMeasureBeta (hα j) (hβ j)
  have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j < p.1} := by
    rw [show {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j < p.1} =
      ⋂ j : Fin n, {p | p.2 j < p.1} by ext p; simp]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst
  rw [Measure.prod_apply hm]
  apply lintegral_congr
  intro x
  rw [show Prod.mk x ⁻¹' {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j < p.1} =
    Set.pi Set.univ (fun _ : Fin n => Set.Iio x) by ext p; simp]
  exact Measure.pi_pi _ _
