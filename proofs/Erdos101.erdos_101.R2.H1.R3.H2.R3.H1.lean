import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H1 := by
  intro S T₀ a b d habd e he
  obtain ⟨hab1, hvec, hdeq⟩ := habd e he
  have hda_u : d e.1 e.2.1 * a e.1 e.2.2 = b e.2.1 e.2.2 := by
    rw [hdeq, div_mul_cancel]
  have hda : (d e.1 e.2.1 : ℝ) * (a e.1 e.2.2 : ℝ) = (b e.2.1 e.2.2 : ℝ) := by
    exact congrArg Units.val hda_u
  have hmul1 : (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 := by
    nlinarith
  have hne0 : (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul1
    exact zero_ne_one hmul1
  refine ⟨hne0, hmul1, ?_⟩
  rw [← hvec, smul_sub]
  have hx1 : (e.1 : ℝ²) = ((a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ)) • (e.1 : ℝ²) := by
    rw [hab1, one_smul]
  conv_lhs => rhs; rw [hx1]
  rw [add_smul]
  abel
