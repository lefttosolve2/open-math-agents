import OMAStatements.S_mo_111229

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_111229.main := by
  intro Ω _ μ f g h
  filter_upwards [h] with x hx
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hx)
  exact ⟨C, fun n => by simpa [Real.norm_eq_abs] using hC _ (Set.mem_range_self n)⟩
