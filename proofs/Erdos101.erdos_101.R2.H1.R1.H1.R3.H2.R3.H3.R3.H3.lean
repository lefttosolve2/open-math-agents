import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H3.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H3.R3
-- Credit: @joffewilliam
-- A point of W on one of the lines cannot lie in B, because the lines avoid B.

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R3.H3 := by
  intro W B A hA L hL p hp
  obtain ⟨hpW, hpL⟩ := Finset.mem_filter.1 hp
  exact Finset.mem_sdiff.2 ⟨hpW, fun hpB => hA L hL p hpB hpL⟩
