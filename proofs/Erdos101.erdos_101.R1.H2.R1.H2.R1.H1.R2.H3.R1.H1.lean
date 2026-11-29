import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1.H1
  intro S T hinj
  classical
  rw [← Finset.card_image_of_injOn hinj]
  calc _ ≤ ((Finset.univ : Finset (S × S)).image
        (fun u => line[ℝ, ((u.1 : S) : ℝ²), ((u.2 : S) : ℝ²)])).card := by
        apply Finset.card_le_card
        intro L hL
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hL
        exact Finset.mem_image.mpr ⟨(t.1, t.2.1), Finset.mem_univ _, rfl⟩
    _ ≤ (Finset.univ : Finset (S × S)).card := Finset.card_image_le
    _ = S.card ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, sq]

end ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1.H1 := ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1.leaf

