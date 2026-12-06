import OMAReductions.R_OeisA2_density_one_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H2_R1.H1 := by
  intro hnat ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨B, hB⟩ := hnat (n + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max B 1, fun b hb => ?_⟩
  have hcount := hB b (le_trans (le_max_left B 1) hb)
  have hb1 : 1 ≤ b := le_trans (le_max_right B 1) hb
  have hnum : (({n : ℕ | OeisA2.a n = 1} ∩ Set.univ) ∩ Set.Iio b).ncard =
      ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext m
    simp [and_comm]
  have hden : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
    rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  rw [Set.partialDensity, hnum, hden]
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hεk : 1 < ε * ((n : ℝ) + 1) := by
    rw [div_lt_iff₀ hk] at hn
    exact hn
  have hcR : ((n : ℝ) + 1) * (b : ℝ) ≤
      2 * (((n : ℝ) + 1) * (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) + b) := by
    exact_mod_cast hcount
  rw [le_div_iff₀ hbpos]
  have key : 2 * ((n : ℝ) + 1) * ((1 / 2 - ε) * (b : ℝ)) ≤
      2 * ((n : ℝ) + 1) * (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) := by
    nlinarith [mul_pos (sub_pos.mpr hεk) hbpos]
  exact le_of_mul_le_mul_left key (by positivity)
