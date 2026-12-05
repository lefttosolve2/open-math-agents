import OMAStatements.S_mo_308475

open scoped ENNReal
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  have htop : ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ := by
    rw [Measure.prod_prod, Real.volume_Ioi, Real.volume_univ, ENNReal.top_mul_top]
  refine ⟨htop, ?_⟩
  intro c hc
  rw [htop, ENNReal.mul_top hc]
  exact ENNReal.top_ne_one
