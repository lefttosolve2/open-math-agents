import OMAReductions.R_OeisA71532_conjecture3_R1_H2_R1

open Filter OeisA71532

theorem OMA.solution : OMA.R_OeisA71532_conjecture3_R1_H2_R1.H1 := by
  intro h
  obtain ⟨k, N, hk1, hN⟩ := h
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : (0 : ℝ) < (k : ℝ) * (Real.log 2) ^ 2 := by positivity
  refine ⟨1 / ((k : ℝ) * (Real.log 2) ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlt_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt_powR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt_pow
  have hlog_lt : Real.log (n : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h1 := Real.log_lt_log hn_pos hlt_powR
    rwa [Real.log_pow] at h1
  have hlog_sq_le : Real.log (n : ℝ) ^ 2 ≤ (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) * (Real.log 2) ^ 2 := by
    have hsq := sq_le_sq' (by linarith) hlog_lt.le
    calc
      Real.log (n : ℝ) ^ 2 ≤ (((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 := hsq
      _ = (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) * (Real.log 2) ^ 2 := by push_cast; ring
  have han : ((((Nat.log 2 n + 1) ^ 2 : ℕ) : ℤ) : ℝ) ≤ ((k : ℤ) * a n : ℝ) := by
    exact_mod_cast hN n hnN
  have han' : (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) * (a n : ℝ) := by
    simpa using han
  have hmul : Real.log (n : ℝ) ^ 2 ≤ (k : ℝ) * (Real.log 2) ^ 2 * (a n : ℝ) := by
    have hstep := mul_le_mul_of_nonneg_right han' (sq_nonneg (Real.log 2))
    linarith
  rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hlogn_pos)]
  linarith
