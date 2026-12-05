import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R2

/-!
# Tiny extra geometry & subset lemmas for Wave-7 5-pt Erdos101 reductions (28 slots)
-/

namespace Scratch101W7

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

theorem w7_sub_card_le :
    ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S →
      X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card :=
  fun _ _ _ _ hX hY hZ => ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩

end Scratch101W7

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R2.H2 := Scratch101W7.w7_sub_card_le
