import OMAStatements.S_mo_446144

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g ⟨f0, fz, fa, fm⟩ ⟨g0, gz, ga, gm⟩
  refine ⟨fun x => add_nonneg (f0 x) (g0 x), fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun x y => ?_, fun x y => ?_⟩
  · have hf : f x = 0 := le_antisymm (by linarith [g0 x]) (f0 x)
    exact (fz x).mp hf
  · subst h
    simp [(fz 0).mpr rfl, (gz 0).mpr rfl]
  · linarith [fa x y, ga x y]
  · have h1 := fm x y
    have h2 := gm x y
    nlinarith [mul_nonneg (f0 x) (g0 y), mul_nonneg (g0 x) (f0 y)]
