import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3

/-! The union is nonempty and `η > 0`, so `T` has positive size. Any triple of `T` gives a point in each of
`W1`, `W2`, `W3`. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H1 := by
  intro η hη W1 W2 W3 hcard T hT hmem
  have h1 : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) := Nat.cast_pos.mpr hcard
  have hpos : (0 : ℝ) < η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 := mul_pos hη (pow_pos h1 2)
  have hTpos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le hpos hT
  have hTne : T.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hTpos)
  obtain ⟨e, he⟩ := hTne
  obtain ⟨h1', h2', h3'⟩ := hmem e he
  exact ⟨Finset.card_pos.mpr ⟨_, h1'⟩, Finset.card_pos.mpr ⟨_, h2'⟩,
    Finset.card_pos.mpr ⟨_, h3'⟩⟩
