import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1.H1 := by
  intro h δ hδ
  obtain ⟨q, hq_gt⟩ := exists_nat_gt (1 / δ)
  have hq1 : 1 ≤ q := by
    by_contra hlt
    have hq0 : q = 0 := by omega
    subst hq0
    have h1 : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hinv_le : (1 : ℝ) / (q : ℝ) ≤ δ := by
    rw [div_le_iff₀ hq_pos]
    have h1 : (1 : ℝ) < δ * (q : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hq_gt
      linarith
    linarith
  obtain ⟨K, hK⟩ := h q hq1
  refine ⟨max K 3, fun k m hk hkm => ?_⟩
  have hkK : K ≤ k := le_trans (le_max_left K 3) hk
  have hk3 : 3 ≤ k := le_trans (le_max_right K 3) hk
  have hm3 : 3 ≤ m := le_trans hk3 hkm
  have hRk_pos : (0 : ℝ) < (SimpleGraph.classicalRamsey k k : ℝ) := by
    have hlt := OMA.R_Erdos1030_erdos_1030_R2.erdos_1947_lower_bound hk3
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hlt
  have hRm_pos : (0 : ℝ) < (SimpleGraph.classicalRamsey m m : ℝ) := by
    have hlt := OMA.R_Erdos1030_erdos_1030_R2.erdos_1947_lower_bound hm3
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hlt
  have hnat := hK k m hkK hkm
  have hreal :
      (q : ℝ) * ((SimpleGraph.classicalRamsey (m + 1) (m + 1) : ℝ) *
        (SimpleGraph.classicalRamsey k k : ℝ)) ≤
      (q : ℝ) * ((SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) *
        (SimpleGraph.classicalRamsey m m : ℝ)) +
      (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) := by
    exact_mod_cast hnat
  have hden_pos :
      0 < (q : ℝ) * (SimpleGraph.classicalRamsey m m : ℝ) *
        (SimpleGraph.classicalRamsey k k : ℝ) := by
    positivity
  have hdiv :
      (SimpleGraph.classicalRamsey (m + 1) (m + 1) : ℝ) / (SimpleGraph.classicalRamsey m m : ℝ) ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) +
        1 / (q : ℝ) := by
    have hstep := div_le_div_of_nonneg_right hreal hden_pos.le
    have hlhs :
        (q : ℝ) * ((SimpleGraph.classicalRamsey (m + 1) (m + 1) : ℝ) *
          (SimpleGraph.classicalRamsey k k : ℝ)) /
        ((q : ℝ) * (SimpleGraph.classicalRamsey m m : ℝ) *
          (SimpleGraph.classicalRamsey k k : ℝ)) =
        (SimpleGraph.classicalRamsey (m + 1) (m + 1) : ℝ) /
          (SimpleGraph.classicalRamsey m m : ℝ) := by
      field_simp [hq_pos.ne', hRm_pos.ne', hRk_pos.ne']
    have hrhs :
        ((q : ℝ) * ((SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) *
          (SimpleGraph.classicalRamsey m m : ℝ)) +
        (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)) /
        ((q : ℝ) * (SimpleGraph.classicalRamsey m m : ℝ) *
          (SimpleGraph.classicalRamsey k k : ℝ)) =
        (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) /
          (SimpleGraph.classicalRamsey k k : ℝ) + 1 / (q : ℝ) := by
      field_simp [hq_pos.ne', hRm_pos.ne', hRk_pos.ne']
    linarith
  linarith
