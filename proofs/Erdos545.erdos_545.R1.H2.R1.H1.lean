import OMAReductions.R_Erdos545_erdos_545_R1_H2_R1
import Mathlib

open Filter Asymptotics
open Filter SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos545_erdos_545_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos545_erdos_545_R1_H2_R1.H1
  intro h
  simpa only [Filter.eventually_atTop, Filter.frequently_atTop, ge_iff_le] using h
