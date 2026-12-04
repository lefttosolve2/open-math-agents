import OMAStatements.S_mo_308475
import Mathlib

-- Problem: Extreme points in d-dimensional quadrant hull
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- The half plane has infinite Lebesgue measure, and no multiple of infinity equals one.

theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  have h : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ := by
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioi, Real.volume_univ]
    simp
  refine ⟨h, fun c hc => ?_⟩
  rw [h, ENNReal.mul_top hc]
  simp
