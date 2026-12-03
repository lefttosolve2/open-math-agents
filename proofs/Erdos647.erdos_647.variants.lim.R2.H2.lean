import OMAReductions.R_Erdos647_erdos_647_variants_lim_R2
import Mathlib

/-! The hypothesis is the definition of tending to infinity along the naturals. -/

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R2.H2 := by
  intro h
  exact Filter.tendsto_atTop.mpr fun M => Filter.eventually_atTop.mpr (h M)
