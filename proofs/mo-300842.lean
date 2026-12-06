import OMAStatements.S_mo_300842

-- Problem: Other than Brownian motion, when else is it possible to define "normalized weighted infinite dimensional Lebesgue measure"?
-- Upstream: formal-conjectures statements/mo-300842.lean:0 (declaration OMA.S_mo_300842.main)
-- Credit: @kub-inst (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_300842.main := by
  refine ⟨MeasureTheory.Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1),
    inferInstance, ?_⟩
  intro I
  exact MeasureTheory.Measure.infinitePi_map_restrict (μ := fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
