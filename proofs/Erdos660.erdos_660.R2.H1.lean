import OMAReductions.R_Erdos660_erdos_660_R2

theorem OMA.solution : OMA.R_Erdos660_erdos_660_R2.H1 := by
  unfold OMA.R_Erdos660_erdos_660_R2.H1
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  filter_upwards [h k] with n hn P hP hPV
  have h2 : ((k : ℝ) * n) ≤ 2 * ((k : ℝ) + 1) * (distinctDistances P : ℝ) := by
    exact_mod_cast hn P hP hPV
  have hk1 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hεk : 1 < ε * k := by
    rw [div_lt_iff₀ hε] at hk
    linarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have key : (1 - ε) * ((n : ℝ) / 2) * (2 * ((k : ℝ) + 1)) ≤
      (distinctDistances P : ℝ) * (2 * ((k : ℝ) + 1)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hεk.le) hn0, mul_nonneg hε.le hn0]
  exact le_of_mul_le_mul_right key hk1
