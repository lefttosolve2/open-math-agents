import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2

/-! Finiteness of exactly-four-point lines determined by a finite planar set. -/

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R3.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R3.H3.R2
-- Credit: @lnv-louis
-- H2 := ∀ S : Finset ℝ², (linesWithPointsFor 4 (S : Set ℝ²)).Finite

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2.H2 := by
  intro S
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun e => line[ℝ, e.1, e.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)
  exact (Finset.finite_toSet _).subset hsub

