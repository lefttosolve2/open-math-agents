import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1.H1 := by
  intro h δ hδ
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_trans (by positivity) hq
  have hq1 : 1 ≤ q := by exact_mod_cast hq0
  obtain ⟨K, hK⟩ := h q hq1
  refine ⟨max K 3, ?_⟩
  intro k m hk hkm
  have hk3 : 3 ≤ k := le_trans (le_max_right _ _) hk
  have hKk : K ≤ k := le_trans (le_max_left _ _) hk
  have hm3 : 3 ≤ m := le_trans hk3 hkm
  have he : (0 : ℝ) < (SimpleGraph.classicalRamsey k k : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _)
      (OMA.R_Erdos1030_erdos_1030_R2.erdos_1947_lower_bound hk3)
  have hb : (0 : ℝ) < (SimpleGraph.classicalRamsey m m : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _)
      (OMA.R_Erdos1030_erdos_1030_R2.erdos_1947_lower_bound hm3)
  have hmain : (q : ℝ) * ((SimpleGraph.classicalRamsey (m + 1) (m + 1) : ℝ) *
      (SimpleGraph.classicalRamsey k k : ℝ)) ≤
      (q : ℝ) * ((SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) *
        (SimpleGraph.classicalRamsey m m : ℝ)) +
        (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) := by
    exact_mod_cast hK k m hKk hkm
  have hqδ : 1 / (q : ℝ) ≤ δ := by
    rw [div_lt_iff₀ hδ] at hq
    rw [div_le_iff₀ hq0]
    linarith
  generalize (SimpleGraph.classicalRamsey (m + 1) (m + 1) : ℝ) = a at hmain ⊢
  generalize (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) = c at hmain ⊢
  generalize (SimpleGraph.classicalRamsey m m : ℝ) = b at hb hmain ⊢
  generalize (SimpleGraph.classicalRamsey k k : ℝ) = e at he hmain ⊢
  have h1 : a / b ≤ c / e + 1 / (q : ℝ) := by
    rw [div_le_iff₀ hb]
    have h2 : (c / e + 1 / (q : ℝ)) * b = ((q : ℝ) * (c * b) + b * e) / ((q : ℝ) * e) := by
      field_simp
    rw [h2, le_div_iff₀ (by positivity)]
    linarith
  linarith
