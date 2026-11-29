import OMAReductions.R_Erdos1053_erdos_1053_R1

-- Credit: @Oceanswave
/-! Double-log inversion, `IsPerfectFor` unfolding, and infimum-filter bridge
(`Erdos1053.erdos_1053.R1.H1`). -/

open ArithmeticFunction Filter
open scoped ArithmeticFunction.sigma Classical

theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_R1.H1 := by
  intro h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set C : ℕ := max 1 ⌈4 / c⌉₊
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hC_bound : 4 / (C : ℝ) ≤ c := by
    have h1 : 4 / c ≤ (⌈4 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈4 / c⌉₊ : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : 4 / c ≤ (C : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hc] at h3
    rw [div_le_iff₀ hC_pos]
    linarith
  obtain ⟨N, hN⟩ := h2 C hC1
  rw [Filter.eventually_inf_principal]
  have hL2_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards
    [eventually_ge_atTop (max N 16),
     hL2_top.eventually (eventually_ge_atTop (1 : ℝ))]
    with n hn hL2_ge1 hperf
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  obtain ⟨k, hpos, hsig⟩ := hperf
  have hsig_eq : σ 1 n = k * n := by simpa [Nat.iterate] using hsig
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
  have hratio : (σ 1 n : ℝ) / (n : ℝ) = (k : ℝ) := by
    rw [hsig_eq]
    push_cast
    field_simp
  have hdexp : 2 ^ (2 ^ (C * k)) ≤ n := hN n k hnN hpos hsig_eq
  have hdexp_r : ((2 ^ (2 ^ (C * k)) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdexp
  have hdexp_pos : (0 : ℝ) < ((2 ^ (2 ^ (C * k)) : ℕ) : ℝ) := by positivity
  have hlog1 : ((2 ^ (C * k) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    calc ((2 ^ (C * k) : ℕ) : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ (2 ^ (C * k))) := by rw [Real.log_pow]
      _ = Real.log ((2 ^ (2 ^ (C * k)) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Real.log (n : ℝ) := Real.log_le_log hdexp_pos hdexp_r
  have hprod_pos : (0 : ℝ) < ((2 ^ (C * k) : ℕ) : ℝ) * Real.log 2 := by positivity
  have hlog2_neg : (-1 : ℝ) ≤ Real.log (Real.log 2) := by
    have h1 : Real.exp (-1) ≤ Real.log 2 := by
      have hexp_lt : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      linarith
    have := Real.log_le_log (Real.exp_pos (-1)) h1
    rwa [Real.log_exp] at this
  have hlog_step2 :
      ((C * k : ℕ) : ℝ) * Real.log 2 + Real.log (Real.log 2) ≤ Real.log (Real.log (n : ℝ)) := by
    calc ((C * k : ℕ) : ℝ) * Real.log 2 + Real.log (Real.log 2)
        = Real.log ((2 : ℝ) ^ (C * k)) + Real.log (Real.log 2) := by rw [Real.log_pow]
      _ = Real.log (((2 ^ (C * k) : ℕ) : ℝ) * Real.log 2) := by
          rw [Real.log_mul (by positivity) hlog2_pos.ne']
          push_cast
          rfl
      _ ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log hprod_pos hlog1
  have hCk_bound : (C : ℝ) * (k : ℝ) * (1 / 2 : ℝ) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    have h1 : (C : ℝ) * (k : ℝ) * (1 / 2 : ℝ) ≤ ((C * k : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      have hnn : (0 : ℝ) ≤ (C : ℝ) * (k : ℝ) := by positivity
      nlinarith
    linarith
  have hk_bound : (k : ℝ) ≤ c * Real.log (Real.log (n : ℝ)) := by
    have h1 : (k : ℝ) ≤ (4 / (C : ℝ)) * Real.log (Real.log (n : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hC_pos]
      linarith
    have h2' : (4 / (C : ℝ)) * Real.log (Real.log (n : ℝ)) ≤ c * Real.log (Real.log (n : ℝ)) := by
      nlinarith
    exact h1.trans h2'
  rw [hratio, Real.norm_of_nonneg (Nat.cast_nonneg k), Real.norm_of_nonneg (by linarith)]
  exact hk_bound
