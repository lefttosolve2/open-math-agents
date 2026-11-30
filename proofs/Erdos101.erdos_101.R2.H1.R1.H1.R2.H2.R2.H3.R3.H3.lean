import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R3
-- Credit: @joffewilliam
-- A dense family is nonempty, and one of its triples puts a point in each of the three sets.

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3.H3 := by
  intro ρ hρ S S1 S2 S3 hS T' hT hmem
  have hn : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hTR : (0 : ℝ) < (T'.card : ℝ) := lt_of_lt_of_le (mul_pos hρ (pow_pos hn 2)) hT
  have hTpos : 0 < T'.card := by exact_mod_cast hTR
  obtain ⟨e, he⟩ := Finset.card_pos.1 hTpos
  obtain ⟨h1, h2, h3⟩ := hmem e he
  exact ⟨Finset.card_pos.2 ⟨_, h1⟩, Finset.card_pos.2 ⟨_, h2⟩, Finset.card_pos.2 ⟨_, h3⟩⟩
