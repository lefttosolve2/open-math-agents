import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1.H1 := by
  intro h δ hδ
  let q : ℕ := max 1 ⌈1 / δ⌉₊
  have hq1 : 1 ≤ q := le_max_left 1 _
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq1)
  have hqδ : 1 / (q : ℝ) ≤ δ := by
    have h1 : 1 / δ ≤ (q : ℝ) := by
      have hceil : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil (1 / δ)
      have hmax : (⌈1 / δ⌉₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_max_right 1 ⌈1 / δ⌉₊
      exact hceil.trans hmax
    rw [div_le_iff₀ hqpos]
    have h2 : 1 ≤ (q : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    linarith
  obtain ⟨K, hK⟩ := h q hq1
  refine ⟨max K 1, fun k m hk hkm => ?_⟩
  have hkK : K ≤ k := (le_max_left K 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
  have hm1 : 1 ≤ m := hk1.trans hkm
  have hRk_pos : (0 : ℝ) < (SimpleGraph.classicalRamsey k k : ℝ) := by
    have : 0 < SimpleGraph.classicalRamsey k k :=
      lt_of_lt_of_le (by omega) (OMA.R_Erdos1030_erdos_1030_R1.le_classicalRamsey_diag hk1)
    exact_mod_cast this
  have hRm_pos : (0 : ℝ) < (SimpleGraph.classicalRamsey m m : ℝ) := by
    have : 0 < SimpleGraph.classicalRamsey m m :=
      lt_of_lt_of_le (by omega) (OMA.R_Erdos1030_erdos_1030_R1.le_classicalRamsey_diag hm1)
    exact_mod_cast this
  have hnat := hK k m hkK hkm
  have hreal :
      (q : ℝ) * ((SimpleGraph.classicalRamsey (m + 1) m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)) ≤
      (q : ℝ) * ((SimpleGraph.classicalRamsey (k + 1) k : ℝ) * (SimpleGraph.classicalRamsey m m : ℝ)) +
        (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) := by
    exact_mod_cast hnat
  have hdenom_pos :
      (0 : ℝ) < (q : ℝ) * (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) := by
    positivity
  have hdiv :
      (SimpleGraph.classicalRamsey (m + 1) m : ℝ) / (SimpleGraph.classicalRamsey m m : ℝ) ≤
      (SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) + 1 / (q : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hreal hdenom_pos.le
    have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
    have hRkne : (SimpleGraph.classicalRamsey k k : ℝ) ≠ 0 := hRk_pos.ne'
    have hRmne : (SimpleGraph.classicalRamsey m m : ℝ) ≠ 0 := hRm_pos.ne'
    have hL :
        (q : ℝ) * ((SimpleGraph.classicalRamsey (m + 1) m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)) /
          ((q : ℝ) * (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)) =
        (SimpleGraph.classicalRamsey (m + 1) m : ℝ) / (SimpleGraph.classicalRamsey m m : ℝ) := by
      field_simp
    have hR :
        ((q : ℝ) * ((SimpleGraph.classicalRamsey (k + 1) k : ℝ) * (SimpleGraph.classicalRamsey m m : ℝ)) +
          (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)) /
          ((q : ℝ) * (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)) =
        (SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) + 1 / (q : ℝ) := by
      field_simp
    linarith
  linarith
