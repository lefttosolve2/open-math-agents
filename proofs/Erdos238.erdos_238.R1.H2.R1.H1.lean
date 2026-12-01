import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R1_H2_R1.H1 := by
  intro A hA
  refine ⟨⌈A⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have hAa : A ≤ ((⌈A⌉₊ + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil A).trans (by exact_mod_cast Nat.le_succ ⌈A⌉₊)
  filter_upwards [Filter.eventually_ge_atTop (max 1 ((64 * A + 8) ^ 2))] with x hx
  have hx1 : (1 : ℝ) ≤ x := le_of_max_le_left hx
  have hx2 : (64 * A + 8) ^ 2 ≤ x := le_of_max_le_right hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx1
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  refine le_min ?_ ?_
  · have hu_pos : 0 < Real.sqrt (Real.sqrt x) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx0)
    have hlog_u : Real.log (Real.sqrt (Real.sqrt x)) = Real.log x / 4 := by
      rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx0.le]
      ring
    have hlog_le : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
      have h := Real.log_le_sub_one_of_pos hu_pos
      linarith
    have hsq_le : (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
      have h1 : (Real.log x) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt x)) ^ 2 :=
        pow_le_pow_left₀ hlog0 hlog_le 2
      have h2 : (4 * Real.sqrt (Real.sqrt x)) ^ 2 = 16 * Real.sqrt x := by
        calc (4 * Real.sqrt (Real.sqrt x)) ^ 2
            = 16 * (Real.sqrt (Real.sqrt x)) ^ 2 := by ring
          _ = 16 * Real.sqrt x := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
      linarith
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt x :=
      Real.le_sqrt_of_sq_le (by linarith : (1 : ℝ) ^ 2 ≤ x)
    have hsqrt_lb : 64 * A + 8 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hx2
    have hprod_le : (64 * A + 8) * Real.sqrt x ≤ x := by
      calc (64 * A + 8) * Real.sqrt x
          ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hsqrt_lb (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx0.le
    have hfl_le : (⌊A * (Real.log x) ^ 2⌋₊ : ℝ) ≤ A * (Real.log x) ^ 2 :=
      Nat.floor_le (by positivity)
    have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hmul4_r : ((⌊A * (Real.log x) ^ 2⌋₊ * 4 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      push_cast
      nlinarith
    have hmul4 : ⌊A * (Real.log x) ^ 2⌋₊ * 4 ≤ ⌊x⌋₊ := by exact_mod_cast hmul4_r
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr hmul4
  · set m : ℕ := Nat.log 2 (⌊x⌋₊ + 1) + 1
    have hpow_gt : ⌊x⌋₊ + 1 < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (⌊x⌋₊ + 1)
    have hx_le_pow : x ≤ (2 : ℝ) ^ m := by
      have h1 : x ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact (Nat.lt_floor_add_one x).le
      have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hpow_gt.le
      simpa using h1.trans h2
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_m : Real.log x ≤ (m : ℝ) := by
      have h1 : Real.log x ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hx0 hx_le_pow
      rw [Real.log_pow] at h1
      nlinarith
    have hsq_m : (Real.log x) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 hlog_m 2
    refine Nat.floor_le_of_le ?_
    calc A * (Real.log x) ^ 2
        ≤ ((⌈A⌉₊ + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 :=
          mul_le_mul hAa hsq_m (sq_nonneg _) (by positivity)
      _ = (((⌈A⌉₊ + 1) * m ^ 2 : ℕ) : ℝ) := by push_cast; ring
