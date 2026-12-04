import OMAReductions.R_Erdos455_erdos_455_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H2_R1.H1 := by
  intro h q hq hp ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : (0:ℝ) < m := lt_trans (by positivity) hm
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hm1 : 1 ≤ m := hm0'
  obtain ⟨D₀, hD⟩ := h q hq hp m hm1
  filter_upwards [Filter.eventually_ge_atTop D₀] with D hD' M
  have key0 := hD D hD' M
  set c := ((Finset.range M).filter
    (fun n => q (n + 1) - q n ≤ D ∧ 3 ∣ q (n + 1) - q n)).card with hc
  have key : (m:ℝ) * (c:ℝ) ≤ (D:ℝ) := by exact_mod_cast key0
  have hεm : 1 ≤ ε * m := by
    have h2 := (div_lt_iff₀ hε).mp hm
    linarith
  have hc0 : (0:ℝ) ≤ (c:ℝ) := Nat.cast_nonneg c
  nlinarith [mul_nonneg (sub_nonneg.mpr hεm) hc0, mul_nonneg hε.le (sub_nonneg.mpr key)]
