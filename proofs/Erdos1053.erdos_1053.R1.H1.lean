import OMAReductions.R_Erdos1053_erdos_1053_R1

-- Step Erdos1053.erdos_1053.R1.H1
-- Credit: @xor2k

open ArithmeticFunction Filter
open scoped ArithmeticFunction.sigma Classical

theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  obtain ⟨C₀, hC₀_lt⟩ := exists_nat_gt (1 / (c * Real.log 2))
  have hC₀_pos : 1 ≤ C₀ := by
    have hpos : (0 : ℝ) < (C₀ : ℝ) := lt_trans (by positivity) hC₀_lt
    exact Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < C₀)
  obtain ⟨N, hN⟩ := h (2 * C₀) (by omega)
  have hmem : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n : ℕ | ∃ k, Nat.IsPerfectFor n 1 k},
      max N 3 ≤ n ∧ ∃ k, Nat.IsPerfectFor n 1 k := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop (max N 3)] with n hn hperf
    exact ⟨hn, hperf⟩
  filter_upwards [hmem] with n ⟨hn, k, hk_perf⟩
  have hnN : N ≤ n := le_trans (le_max_left N 3) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right N 3) hn
  have hn_pos : 0 < n := by omega
  have hsig : σ 1 n = k * n := hk_perf.2
  have hratio : (σ 1 n : ℝ) / (n : ℝ) = (k : ℝ) := by
    rw [hsig, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast hn_pos.ne')]
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h3 : Real.exp 1 < (n : ℝ) := by
      have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  rw [hratio, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k),
    Real.norm_eq_abs, abs_of_pos hloglog_pos]
  rcases k with _ | k'
  · simp only [Nat.cast_zero]
    exact mul_nonneg (le_of_lt hc) (le_of_lt hloglog_pos)
  · set k : ℕ := k' + 1
    have hk_pos : 1 ≤ k := by omega
    have h22 : 2 ^ (2 ^ (2 * C₀ * k)) ≤ n := hN n k hnN hn_pos hsig
    have h22R : ((2 : ℝ)) ^ (2 ^ (2 * C₀ * k)) ≤ (n : ℝ) := by exact_mod_cast h22
    have hlogn_ge : ((2 ^ (2 * C₀ * k) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (2 * C₀ * k))) h22R
      rwa [Real.log_pow] at h1
    have hpow_ge : (2 : ℝ) ^ (C₀ * k) ≤ Real.log (n : ℝ) := by
      have hexp_le : C₀ * k + 1 ≤ 2 * C₀ * k := by nlinarith
      have hnat_pow : 2 ^ (C₀ * k + 1) ≤ 2 ^ (2 * C₀ * k) :=
        Nat.pow_le_pow_right (by omega) hexp_le
      have hreal_pow : (2 : ℝ) ^ (C₀ * k) * 2 ≤ ((2 ^ (2 * C₀ * k) : ℕ) : ℝ) := by
        have : (2 : ℝ) ^ (C₀ * k + 1) ≤ ((2 ^ (2 * C₀ * k) : ℕ) : ℝ) := by exact_mod_cast hnat_pow
        rwa [pow_succ] at this
      have hstep : (2 : ℝ) ^ (C₀ * k) ≤ ((2 ^ (2 * C₀ * k) : ℕ) : ℝ) * Real.log 2 := by
        nlinarith [hlog2, hreal_pow]
      exact hstep.trans hlogn_ge
    have hloglog_ge : ((C₀ * k : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.log (n : ℝ)) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (C₀ * k)) hpow_ge
      rwa [Real.log_pow] at h1
    have hcC : 1 < c * ((C₀ : ℝ) * Real.log 2) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < c * Real.log 2)).mp hC₀_lt
      linarith
    push_cast at hloglog_ge
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (k : ℝ)
        = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) * (c * ((C₀ : ℝ) * Real.log 2)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hcC) hk_nn
      _ = c * ((C₀ : ℝ) * (k : ℝ) * Real.log 2) := by ring
      _ ≤ c * Real.log (Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hloglog_ge (le_of_lt hc)
