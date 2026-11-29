import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R3
-- Credit: @josusanmartin
-- A positive lower bound on the cardinality gives an element, whose first coordinate lies in S.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H1 := by
  intro δ hδ n hn S T' h
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hprod : (0 : ℝ) < δ * (n : ℝ) ^ 2 := by positivity
  have hpos : (0 : ℝ) < (T'.card : ℝ) := lt_of_lt_of_le hprod h
  have hne : T'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  refine ⟨hne, ?_⟩
  obtain ⟨t, _⟩ := hne
  exact Finset.card_pos.mpr ⟨t.1.1, t.1.2⟩
