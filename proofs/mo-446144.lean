import OMAStatements.S_mo_446144

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g ⟨hf0, hfz, hfa, hfm⟩ ⟨hg0, hgz, hga, hgm⟩
  refine ⟨fun x => add_nonneg (hf0 x) (hg0 x), fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · constructor
    · intro h
      exact (hfz x).mp (by linarith [hf0 x, hg0 x])
    · intro h
      simp [(hfz x).mpr h, (hgz x).mpr h]
  · linarith [hfa x y, hga x y]
  · have h1 := hf0 x
    have h2 := hf0 y
    have h3 := hg0 x
    have h4 := hg0 y
    nlinarith [hfm x y, hgm x y]
