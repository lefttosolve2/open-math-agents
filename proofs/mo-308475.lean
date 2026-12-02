import OMAStatements.S_mo_308475
import Mathlib

open scoped ENNReal
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  have h : ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ := by
    rw [Measure.prod_prod, Real.volume_Ioi, Real.volume_univ]
    simp
  refine ⟨h, fun c hc => ?_⟩
  rw [h, ENNReal.mul_top hc]
  simp
