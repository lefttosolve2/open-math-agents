import OMAStatements.S_mo_446144

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g hf hg
  obtain ⟨f0, fz, ft, fm⟩ := hf
  obtain ⟨g0, gz, gt, gm⟩ := hg
  refine ⟨fun x => add_nonneg (f0 x) (g0 x), fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun x y => by linarith [ft x y, gt x y], fun x y => ?_⟩
  · have h' : f x + g x = 0 := h
    exact (fz x).1 (by linarith [f0 x, g0 x])
  · show f x + g x = 0
    rw [(fz x).2 h, (gz x).2 h, add_zero]
  · show f (x * y) + g (x * y) ≤ (f x + g x) * (f y + g y)
    nlinarith [fm x y, gm x y, f0 x, f0 y, g0 x, g0 y, mul_nonneg (f0 x) (g0 y),
      mul_nonneg (g0 x) (f0 y)]
