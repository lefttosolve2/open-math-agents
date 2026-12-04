import OMAReductions.R_GapConjecture_gap_conjecture_R2

open Filter GromovPolynomialGrowth

theorem OMA.solution : OMA.R_GapConjecture_gap_conjecture_R2.H1 := by
  intro h G _ S hfin hgen hsup
  obtain ⟨C, hC, hev⟩ := h G S hfin hgen hsup
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
  set g : ℕ := GrowthFunction S (C * n)
  set l : ℕ := Nat.log 3 g
  have hl_pos : 0 < l := by
    by_contra h0
    have hl0 : l = 0 := by omega
    rw [hl0] at hn
    omega
  have hg_ge : 3 ^ l ≤ g := by
    have hg0 : g ≠ 0 := by
      intro h0
      have : l = 0 := by simp [l, h0]
      omega
    exact Nat.pow_log_le_self 3 hg0
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (l : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg l)]
    exact_mod_cast hn
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.exp_one_lt_d9]
  have h3l_real : (3 : ℝ) ^ l ≤ (g : ℝ) := by exact_mod_cast hg_ge
  have hlog_le : (l : ℝ) * Real.log 3 ≤ Real.log (g : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ l) h3l_real
    rwa [Real.log_pow] at h
  have hl_le_log : (l : ℝ) ≤ Real.log (g : ℝ) := by
    have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    nlinarith
  have hg_pos : (0 : ℝ) < (g : ℝ) := lt_of_lt_of_le (by positivity) h3l_real
  calc Real.exp (Real.sqrt (n : ℝ))
      ≤ Real.exp (Real.log (g : ℝ)) := Real.exp_le_exp.mpr (hsqrt_le.trans hl_le_log)
    _ = (g : ℝ) := Real.exp_log hg_pos
