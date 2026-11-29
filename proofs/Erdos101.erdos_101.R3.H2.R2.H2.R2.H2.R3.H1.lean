import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H1

From `16 * C + 1 ≤ T.card` and `B.card ^ 2 ≤ C * T.card`, `(4 * B.card) ^ 2 < T.card ^ 2`, giving
`4 * B.card < T.card` and `3 * T.card ≤ 4 * (T \ B).card`.

Credit: @DPS0340
-/

namespace Proof45778R3H1

open EuclideanGeometry
open scoped Classical

theorem h1 : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3.H1 := by
  intro C T B h16 hBT hBcard
  have hsq : (4 * B.card) ^ 2 < T.card ^ 2 := by nlinarith
  have h4B : 4 * B.card < T.card := by nlinarith
  have hsum : (T \ B).card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
  exact ⟨h4B, by omega⟩

end Proof45778R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3.H1 :=
  Proof45778R3H1.h1
