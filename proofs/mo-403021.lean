import OMAStatements.S_mo_403021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by

  intro Ω _ μ f g C hb hl
  filter_upwards [MeasureTheory.ae_all_iff.mpr hb, hl] with x hx hlx
  exact le_of_tendsto' hlx.abs hx
