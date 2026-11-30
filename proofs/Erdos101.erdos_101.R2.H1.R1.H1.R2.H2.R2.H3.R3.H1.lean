import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R3
-- Credit: @joffewilliam
-- Membership in the family of four-point lines says exactly that the filtered set has four elements.

open EuclideanGeometry
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3.H1 := by
  intro S _ T' hfour e he
  have h := hfour e he
  dsimp only [linesWithPointsFor] at h
  have eq : ((line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Set ℝ²) ∩ (S : Set ℝ²))
      = ((S.filter fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Finset ℝ²) : Set ℝ²) := by
    ext q
    simp [and_comm]
  have h2 := h.2
  rwa [eq, Set.ncard_coe_finset] at h2
