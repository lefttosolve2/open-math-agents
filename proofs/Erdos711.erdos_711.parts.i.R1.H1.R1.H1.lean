import OMAReductions.R_Erdos711_erdos_711_parts_i_R1_H1_R1
import Mathlib

open Filter Asymptotics
open Filter Asymptotics
open scoped Topology

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1.H1
  intro h
  simpa only [Filter.eventually_atTop, Filter.frequently_atTop, ge_iff_le] using h
