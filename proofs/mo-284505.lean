import OMAStatements.S_mo_284505

-- Problem: mo-284505
-- Upstream: formal-conjectures statements/mo-284505.lean (declaration OMA.S_mo_284505.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Evaluate the Dirac measure and integral at 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [MeasureTheory.Measure.dirac_apply', measurableSet_Icc, measurableSet_Ioo,
      MeasureTheory.integral_dirac, Set.indicator]
