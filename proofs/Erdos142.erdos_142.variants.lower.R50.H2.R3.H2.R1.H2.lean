import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1.H2 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2.H2,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R50.H2.R3.H2.R2.H2.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos142.erdos_142.variants.lower.R50.H2.R3.H2.R2.H2.lean (via LTS Wiki)

open Filter Real
open scoped Topology

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1.H2 := by
  intro C b
  let K : ℝ := C * ((b : ℝ) + 3) ^ C
  have hlim : Tendsto (fun t : ℝ => K * (t ^ C * exp (-t))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero C)
  have hx := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := tendsto_log_atTop.comp hx
  filter_upwards [hx.eventually_ge_atTop 2, ht.eventually_ge_atTop 1,
    ht.eventually (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop (1 : ℕ)] with N hxN htN hbound hN
  let x := log (N : ℝ)
  let t := log x
  change 2 ≤ x at hxN
  change 1 ≤ t at htN
  change K * (t ^ C * exp (-t)) < 1 at hbound
  have hp : 1 ≤ x ^ b := one_le_pow₀ (by linarith) 
  have hlog : log (x ^ b + 1) ≤ ((b : ℝ) + 1) * t := by
    have h := log_le_log (by positivity : 0 < x ^ b + 1)
      (show x ^ b + 1 ≤ x ^ (b + 1) by rw [pow_succ]; nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hxN)])
    simpa [Real.log_pow, Nat.cast_add, t] using h
  have hbase : 0 ≤ 2 + log (x ^ b + 1) := by
    linarith [log_nonneg (show 1 ≤ x ^ b + 1 by linarith)]
  have hpow := pow_le_pow_left₀ hbase
    (show 2 + log (x ^ b + 1) ≤ ((b : ℝ) + 3) * t by linarith) C
  rw [mul_pow] at hpow
  rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (exp_pos t)] at hbound
  rw [exp_log (show 0 < x by linarith)] at hbound
  have hexp : (C : ℝ) * (2 + log (x ^ b + 1)) ^ C ≤ x := by
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C)).trans
      (by simpa [K, mul_assoc] using hbound.le)
  exact (exp_le_exp.mpr hexp).trans_eq (exp_log (by exact_mod_cast (show 0 < N by omega)))
