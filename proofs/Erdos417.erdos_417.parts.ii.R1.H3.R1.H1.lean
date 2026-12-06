import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1
import Mathlib

open Filter Asymptotics
open Nat Set Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1.H1
  intro h
  simpa only [Filter.eventually_atTop, Filter.frequently_atTop, ge_iff_le] using h
