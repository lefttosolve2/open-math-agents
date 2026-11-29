import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2
-- Credit: @joffewilliam
-- The third point is a multiple of the direction vector from the first point.

open EuclideanGeometry
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2.H3 := by
  intro S T' hline e he
  have h : ((e.2.2 : ℝ²) -ᵥ (e.1 : ℝ²)) +ᵥ (e.1 : ℝ²)
      ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    rw [vsub_vadd]
    exact hline e he
  obtain ⟨r, hr⟩ := vadd_left_mem_affineSpan_pair.1 h
  have c : ∀ i : Fin 2, (e.2.2 : ℝ²) i - (e.1 : ℝ²) i
      = r * ((e.2.1 : ℝ²) i - (e.1 : ℝ²) i) := by
    intro i
    have k := congrArg (fun v : ℝ² => v i) hr
    simp at k
    exact k.symm
  rw [c 0, c 1]
  ring
