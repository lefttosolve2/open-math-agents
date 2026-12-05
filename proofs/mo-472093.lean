import OMAStatements.S_mo_472093

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_472093.main := by
  intro d _ v K _ hK
  obtain ⟨F, hF, hmap⟩ := Kernel.exists_measurable_map_eq_unitInterval K
  refine ⟨F, hF, fun x => ⟨hmap x, ?_⟩⟩
  have hFx : Measurable (F x) := hF.comp (measurable_const.prodMk measurable_id)
  exact ae_of_ae_map hFx.aemeasurable (by rw [hmap x]; exact hK x)
