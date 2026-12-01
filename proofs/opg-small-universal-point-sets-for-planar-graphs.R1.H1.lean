import OMAReductions.R_opg_small_universal_point_sets_for_planar_graphs_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1.H1 := by
  unfold OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1.H1
  rintro ⟨C, N, h⟩
  refine ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  obtain ⟨P, hP, hU⟩ := h n hn
  refine ⟨P, ?_, hU⟩
  exact_mod_cast hP
