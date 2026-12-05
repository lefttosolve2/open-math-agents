import OMAReductions.R_OeisA71532_conjecture3_R1_H2_R1

-- Credit: @eltociear
-- Take c = 1/k. For n ≥ max N 2, log n > 0 and n < 2^(log₂ n + 1) gives
-- log n < (log₂ n + 1) log 2 < log₂ n + 1, so log² n < (log₂ n + 1)² ≤ k · a n,
-- which is c ≤ a n / log² n.

open Filter OeisA71532 in
theorem OMA.solution : OMA.R_OeisA71532_conjecture3_R1_H2_R1.H1 := by
  rintro ⟨k, N, hk, h⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / k, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have h1 := h n (le_trans (le_max_left _ _) hn)
  have h1' : (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) * (a n : ℝ) := by exact_mod_cast h1
  push_cast at h1'
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpow : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log n < (Nat.log 2 n : ℝ) + 1 := by
    have := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at this
    push_cast at this
    have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by positivity
    nlinarith
  have hsq : Real.log n ^ 2 ≤ ((Nat.log 2 n : ℝ) + 1) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hkR (by positivity)]
  nlinarith
