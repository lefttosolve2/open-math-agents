import OMAReductions.R_Erdos887_erdos_887_parts_ii_R2
import Mathlib

open Filter Asymptotics Erdos887
open Filter Finset Real

theorem OMA.solution : OMA.R_Erdos887_erdos_887_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos887_erdos_887_parts_ii_R2.H1
  intro h
  simpa only [Filter.eventually_atTop, Filter.frequently_atTop, ge_iff_le] using h
