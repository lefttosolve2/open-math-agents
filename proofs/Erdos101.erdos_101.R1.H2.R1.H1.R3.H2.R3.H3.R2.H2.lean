-- Step Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R3.H3.R2.H2
-- Credit: @filandra (clone of merged proof of Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.H2.R3.H1)

import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2.H2 := by
  intro S
  refine ((S.finite_toSet.prod S.finite_toSet).image
    (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      affineSpan ℝ {pq.1, pq.2})).subset ?_
  rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
  exact ⟨(p, q), Set.mk_mem_prod hp hq, rfl⟩
