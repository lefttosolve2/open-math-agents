import OMAStatements.S_mo_300842

/-!
Proof of `OMA.S_mo_300842.main`:
Realize the countable product of standard Gaussian probability measures via
`MeasureTheory.Measure.infinitePi`, whose probability-measure instance and
`Finset.restrict` marginals match `Measure.pi` directly.
-/

/-- Solution to `OMA.S_mo_300842.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_300842.main := by
  refine ⟨MeasureTheory.Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1),
    inferInstance, fun I => ?_⟩
  simpa using
    (MeasureTheory.Measure.infinitePi_map_restrict
      (μ := fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1) (I := I))
