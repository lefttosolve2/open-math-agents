import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1.H1
  intro S T hT
  calc T.card = (T.image (fun t : S × S × S => (t.1, t.2.1))).card := by
        rw [Finset.card_image_of_injOn]
        intro a ha b hb hab
        apply hT ha hb
        simp only [Prod.mk.injEq] at hab
        obtain ⟨h1, h2⟩ := hab
        simp [h1, h2]
    _ ≤ (Finset.univ : Finset (S × S)).card := Finset.card_le_univ _
    _ = S.card ^ 2 := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, sq]

end ODStep_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1.H1 := ODStep_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1_H1.leaf
