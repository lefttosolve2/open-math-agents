import OMAReductions.R_Erdos368_erdos_368_upper_bound_R1

-- Credit: @Oceanswave
/-! Largest-prime-factor membership and integer-power `rpow`-elimination bridge
(`Erdos368.erdos_368.upper_bound.R1.H1`). -/

open Filter

theorem OMA.solution : OMA.R_Erdos368_erdos_368_upper_bound_R1.H1 := by
  intro h2 ε hε
  set k : ℕ := max 1 ⌈1 / ε⌉₊
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_inv : 1 / (k : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈1 / ε⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : 1 / ε ≤ (k : ℝ) := h1.trans h2'
    rw [div_le_iff₀ hε] at h3
    rw [div_le_iff₀ hk_pos]
    linarith
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hdiv⟩ := h2 k hk1 (max N 4)
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  refine ⟨n, hnN, ?_⟩
  have hprod_gt1 : 1 < n * (n + 1) := by nlinarith
  have hF_prime : (Erdos368.F n).Prime := Nat.prime_maxPrimeFac_of_one_lt _ hprod_gt1
  have hF_dvd : Erdos368.F n ∣ n * (n + 1) := Nat.maxPrimeFac_dvd
  have hlt_pow : (Erdos368.F n : ℝ) ^ k < Real.log (n : ℝ) ^ (2 * k + 1) :=
    hdiv (Erdos368.F n) hF_prime hF_dvd
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have he_lt : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he_lt
    rwa [Real.log_exp] at this
  have hlt1 : (Erdos368.F n : ℝ) < Real.log (n : ℝ) ^ (2 + 1 / (k : ℝ)) := by
    have h1 := Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg _) k) hlt_pow
      (by positivity : (0 : ℝ) < 1 / (k : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ Real.log (n : ℝ))] at h1
    have hexp : ((2 * k + 1 : ℕ) : ℝ) * (1 / (k : ℝ)) = 2 + 1 / (k : ℝ) := by
      push_cast
      field_simp
    rwa [hexp] at h1
  exact hlt1.trans_le (Real.rpow_le_rpow_of_exponent_le hlog_gt1.le (by linarith))
