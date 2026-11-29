import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3
-- Credit: @joffewilliam

open EuclideanGeometry Finset
open scoped Classical Affine

/-- A listed line carries exactly four points of `S`. -/
lemma OMA.four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter fun p => p ∈ L).card = 4 := by
  dsimp only [linesWithPointsFor] at hL
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter fun p => p ∈ L : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  have h := hL.2
  rwa [e, Set.ncard_coe_finset] at h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3.H1 := by
  intro S _ A hA L hL
  exact OMA.four_pts (hA L hL)
