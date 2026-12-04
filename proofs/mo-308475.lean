import OMAStatements.S_mo_308475

open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  let μ := ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have h : μ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ := by
    simp [μ, Measure.prod_prod]
  exact ⟨h, fun c hc => by simp [h, ENNReal.mul_top, hc]⟩
