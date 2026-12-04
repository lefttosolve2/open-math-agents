import OMAStatements.S_mo_308475
import Mathlib

open scoped ENNReal

open Set MeasureTheory OMA.S_mo_308475

theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  have h : ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ := by
    rw [Measure.prod_prod, Real.volume_Ioi, Real.volume_univ]
    simp
  constructor
  · exact h
  · intro c hc
    rw [h]
    simp [hc]