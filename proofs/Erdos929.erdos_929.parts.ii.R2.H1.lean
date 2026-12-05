import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2

open Filter

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R2.H1 := by
  intro h ε hε
  obtain ⟨m', hm'⟩ := exists_nat_one_div_lt hε
  let m : ℕ := m' + 1
  have hm_pos : 0 < m := Nat.succ_pos m'
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h1m : (1 : ℝ) / (m : ℝ) < ε := by simpa [m] using hm'
  have hexp : 1 - ε ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm_pos, Nat.cast_one]
    rw [hm1, sub_div, div_self hm_real.ne']
    linarith
  filter_upwards [h m hm_pos, Filter.eventually_ge_atTop 1] with k hk hk1
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hS_nn : (0 : ℝ) ≤ (Erdos929.S k : ℝ) := Nat.cast_nonneg _
  have hpow : (k : ℝ) ^ (m - 1) ≤ (Erdos929.S k : ℝ) ^ m := by exact_mod_cast hk
  have hrpow1 : (k : ℝ) ^ (1 - ε) ≤ (k : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hk_real hexp
  have hrpow2 : (k : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) =
      ((k : ℝ) ^ (m - 1)) ^ ((m : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hk_nn, Real.rpow_natCast]
  have hrpow3 : ((k : ℝ) ^ (m - 1)) ^ ((m : ℝ)⁻¹) ≤
      ((Erdos929.S k : ℝ) ^ m) ^ ((m : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg hk_nn _) hpow (inv_nonneg.mpr hm_real.le)
  have hrpow4 : ((Erdos929.S k : ℝ) ^ m) ^ ((m : ℝ)⁻¹) = (Erdos929.S k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn, mul_inv_cancel₀ hm_real.ne', Real.rpow_one]
  linarith
