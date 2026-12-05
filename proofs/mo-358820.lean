import OMAStatements.S_mo_358820

-- Problem: mo-358820
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_358820.main := by
  intro R _ n g
  obtain ⟨g₀, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  refine ⟨PUnit, fun _ => 1, ?_, fun _ => ⟨Matrix.GeneralLinearGroup.map
    (OMA.S_mo_358820.laurentSeriesMap (algebraMap R (Localization.Away (1 : R)))) g₀, ?_⟩⟩
  · show Ideal.span (Set.range fun _ : PUnit => (1 : R)) = ⊤
    rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨PUnit.unit, rfl⟩
  · exact (Matrix.ProjGenLinGroup.map_mk _ _).symm
