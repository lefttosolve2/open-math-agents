import OMAStatements.S_mo_403021

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C h hlim
  filter_upwards [ae_all_iff.mpr h, hlim] with x hx hl
  exact le_of_tendsto hl.abs (Eventually.of_forall hx)
