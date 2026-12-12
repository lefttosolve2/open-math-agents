import OMAStatements.S_mo_330454

open MeasureTheory MeasurableSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330454.main) := fun h => by
  let : MeasurableSpace ℝ := ⊥
  obtain ⟨t, st, ht, e⟩ := (h ℝ _ (.dirac 0) {1}).exists_measurable_superset_ae_eq
  rcases measurableSet_bot_iff.1 ht with rfl | rfl
  · exact st rfl
  · simpa [Measure.dirac_apply_of_mem] using ae_eq_univ.1 e.symm
