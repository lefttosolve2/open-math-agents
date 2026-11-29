import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3
-- Credit: @joffewilliam
-- A positive number of triples gives one triple, which puts a point in each of the three sets.

open EuclideanGeometry MvPolynomial
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H1 := by
  intro η hη W1 W2 W3 hn T hT hmem
  have hnR : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) := by exact_mod_cast hn
  have hTR : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (mul_pos hη (pow_pos hnR 2)) hT
  have hTpos : 0 < T.card := by exact_mod_cast hTR
  obtain ⟨e, he⟩ := Finset.card_pos.1 hTpos
  obtain ⟨h1, h2, h3⟩ := hmem e he
  exact ⟨Finset.card_pos.2 ⟨e.1, h1⟩, Finset.card_pos.2 ⟨e.2.1, h2⟩,
    Finset.card_pos.2 ⟨e.2.2, h3⟩⟩
