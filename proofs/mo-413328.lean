import OMAStatements.S_mo_413328

open OMA.S_mo_413328
theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨?_, ?_, ?_, by positivity⟩
  · intro t x y
    dsimp [flow]
    linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq (2*Real.pi*t)
  · intro x y
    simp [flow]
  · simpa [flow] using (((hasDerivAt_id (0:ℝ)).const_mul (2*Real.pi)).sin)
