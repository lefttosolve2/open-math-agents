import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R2.H3.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R1_H1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R1.H1
  intro X Y B hB
  classical
  calc B.card ≤ ((X ×ˢ Y).image (fun u : ℝ² × ℝ² => line[ℝ, u.1, u.2])).card := by
        apply Finset.card_le_card
        intro L hL
        obtain ⟨x, hx, y, hy, rfl⟩ := hB L hL
        exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    _ ≤ (X ×ˢ Y).card := Finset.card_image_le
    _ = X.card * Y.card := Finset.card_product _ _

end ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R1.H1 := ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R1_H1.leaf

