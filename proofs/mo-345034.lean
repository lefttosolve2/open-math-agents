import OMAStatements.S_mo_345034

theorem OMA.solution : type_of% @OMA.S_mo_345034.main := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := b.repr.toEquiv.injective (a₁ := (1:ℝ)) (a₂ := 0) (Subsingleton.elim _ _)
    exact one_ne_zero this
  obtain ⟨i⟩ := hne
  let f : ℝ →+ ℚ := (b.coord i).toAddMonoidHom
  have hf : Function.Surjective f := by
    intro q
    refine ⟨q • (b i : ℝ), ?_⟩
    simp [f]
  let e := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  refine ⟨f.ker, ?_, ?_⟩
  · exact e.toEquiv.symm.surjective.countable
  · exact Infinite.of_injective e.symm e.symm.injective
