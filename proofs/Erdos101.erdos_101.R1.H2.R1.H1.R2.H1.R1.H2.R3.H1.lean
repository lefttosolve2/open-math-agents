import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R3
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R3.H1 := by
  intro S
  classical
  have hsub : linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ((S.offDiag.image (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        affineSpan ℝ ({p.1, p.2} : Set (EuclideanSpace ℝ (Fin 2)))) :
          Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) :
            Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) := by
    intro L hL
    dsimp only [linesWithPointsFor] at hL
    obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩)
  exact (Finset.finite_toSet _).subset hsub
