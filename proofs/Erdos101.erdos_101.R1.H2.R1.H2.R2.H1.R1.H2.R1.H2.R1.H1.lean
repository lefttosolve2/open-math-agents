import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMAE101BXY

open EuclideanGeometry
open scoped Classical

theorem card_le_mul : ∀ (X Y : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, L = line[ℝ, x, y]) →
    B.card ≤ X.card * Y.card := by
  intro X Y B hB
  have hsub : B ⊆ (X ×ˢ Y).image (fun p => line[ℝ, p.1, p.2]) := by
    intro L hL
    obtain ⟨x, hx, y, hy, rfl⟩ := hB L hL
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))

end OMAE101BXY

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 :=
  OMAE101BXY.card_le_mul
