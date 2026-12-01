import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1
import Mathlib

/-!
# Capped dyadic windows dominate fixed log-squared scales

For any `A > 0`, choosing `a = ⌈A⌉₊ + 1` gives `A ≤ a`. Eventually as `x → +∞`:
1. `Real.log x / x^(1/2) → 0` yields `A * (Real.log x)^2 ≤ ⌊x⌋₊ / 4`, hence
   `⌊A * (Real.log x)^2⌋₊ ≤ ⌊x⌋₊ / 4`.
2. Since `x < ⌊x⌋₊ + 1 < 2 ^ (Nat.log 2 (⌊x⌋₊ + 1) + 1)` and `Real.log 2 ≤ 1`,
   `Real.log x ≤ Nat.log 2 (⌊x⌋₊ + 1) + 1`, so
   `A * (Real.log x)^2 ≤ a * (Nat.log 2 (⌊x⌋₊ + 1) + 1)^2`.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R1_H2_R1.H1 := by
  intro A hA
  refine ⟨⌈A⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have ha : A ≤ (⌈A⌉₊ : ℝ) + 1 := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.exp_one_gt_d9]
  have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
  let c : ℝ := 1 / (Real.sqrt (8 * A) + 1)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_sq : A * c ^ 2 ≤ 1 / 8 := by
    have hden_pos : 0 < Real.sqrt (8 * A) + 1 := by positivity
    have hsq_ge : 8 * A ≤ (Real.sqrt (8 * A) + 1) ^ 2 := by
      have hsq : Real.sqrt (8 * A) ^ 2 = 8 * A := Real.sq_sqrt (by linarith)
      have hnn : 0 ≤ Real.sqrt (8 * A) := Real.sqrt_nonneg _
      nlinarith
    dsimp [c]
    rw [div_pow, one_pow, mul_div_assoc', mul_one]
    rw [div_le_div_iff₀ (sq_pos_of_pos hden_pos) (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hev := hlo.bound hc_pos
  filter_upwards [hev, eventually_ge_atTop (8 : ℝ)] with x hx hx8
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  refine le_min ?_ ?_
  · have hrpow_nn : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx_pos.le _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hx
    have hsq : (Real.log x) ^ 2 ≤ (c * x ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hx 2
    have hrpow_sq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    have hAx : A * (Real.log x) ^ 2 ≤ x / 8 := by
      calc A * (Real.log x) ^ 2
          ≤ A * (c * x ^ (1 / 2 : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq hA.le
        _ = (A * c ^ 2) * (x ^ (1 / 2 : ℝ)) ^ 2 := by ring
        _ = (A * c ^ 2) * x := by rw [hrpow_sq]
        _ ≤ (1 / 8) * x := mul_le_mul_of_nonneg_right hc_sq hx_pos.le
        _ = x / 8 := by ring
    have hfl_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hfl_ge : 8 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx8)
    have hdiv : x / 8 ≤ ((⌊x⌋₊ / 4 : ℕ) : ℝ) := by
      have hnat : ⌊x⌋₊ + 1 ≤ 8 * (⌊x⌋₊ / 4) := by omega
      have hreal : (⌊x⌋₊ : ℝ) + 1 ≤ 8 * ((⌊x⌋₊ / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    exact Nat.floor_le_of_le (hAx.trans hdiv)
  · have hlt_nat : ⌊x⌋₊ + 1 < 2 ^ (Nat.log 2 (⌊x⌋₊ + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (⌊x⌋₊ + 1)
    have hx_lt : x < ((2 : ℝ) ^ (Nat.log 2 (⌊x⌋₊ + 1) + 1)) := by
      have h1 : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) < ((2 ^ (Nat.log 2 (⌊x⌋₊ + 1) + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt_nat
      simpa [Nat.cast_pow, Nat.cast_ofNat] using h1.trans h2
    have hlog_le : Real.log x ≤ ((Nat.log 2 (⌊x⌋₊ + 1) + 1 : ℕ) : ℝ) := by
      have h1 : Real.log x ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (⌊x⌋₊ + 1) + 1)) :=
        Real.log_le_log hx_pos hx_lt.le
      rw [Real.log_pow] at h1
      have hnn : (0 : ℝ) ≤ ((Nat.log 2 (⌊x⌋₊ + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsq : (Real.log x) ^ 2 ≤ ((Nat.log 2 (⌊x⌋₊ + 1) + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hprod : A * (Real.log x) ^ 2 ≤
        (((⌈A⌉₊ + 1) * (Nat.log 2 (⌊x⌋₊ + 1) + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast
      have hsq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
      have ha_nn : (0 : ℝ) ≤ ((⌈A⌉₊ : ℝ) + 1) := by positivity
      calc A * (Real.log x) ^ 2
          ≤ ((⌈A⌉₊ : ℝ) + 1) * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_right ha hsq_nn
        _ ≤ ((⌈A⌉₊ : ℝ) + 1) * (((Nat.log 2 (⌊x⌋₊ + 1) : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (by simpa [Nat.cast_add, Nat.cast_one] using hsq) ha_nn
    exact Nat.floor_le_of_le hprod
