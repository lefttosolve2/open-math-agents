import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1
import Mathlib

/-!
# Erdos238.erdos_238.R1.H2.R1.H1: logarithmic windows fit under capped dyadic windows

With a = ⌈A⌉₊ + 1: log x < Nat.log 2 (⌊x⌋₊ + 1) + 1, so A (log x)^2 ≤ a (L + 1)^2; and since
(log x)^2 = o(x), eventually 4 A (log x)^2 ≤ x, which gives the bound ⌊x⌋₊ / 4.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R1_H2_R1.H1 := by
  intro A hA
  refine ⟨⌈A⌉₊ + 1, by omega, ?_⟩
  have hev := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (c := 1 / (4 * A)) (by positivity)
  filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), id,
    abs_of_nonneg (by linarith)] at hx
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hy0 : 0 ≤ A * Real.log x ^ 2 := by positivity
  apply le_min
  · -- the bound ⌊x⌋₊ / 4
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    apply Nat.le_floor
    have h1 : ((⌊A * Real.log x ^ 2⌋₊ : ℕ) : ℝ) ≤ A * Real.log x ^ 2 := Nat.floor_le hy0
    have h2 : 4 * (A * Real.log x ^ 2) ≤ x := by
      have := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 4 * A)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      linarith
    push_cast
    linarith
  · -- the dyadic bound
    set L := Nat.log 2 (⌊x⌋₊ + 1) with hL
    have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hpow : ⌊x⌋₊ + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hx0 : 0 < x := by linarith
    have hlog : Real.log x < (L : ℝ) + 1 := by
      have h1 : Real.log x < Real.log ((2 : ℝ) ^ (L + 1)) := by
        apply Real.log_lt_log hx0
        have : ((⌊x⌋₊ + 1 : ℕ) : ℝ) < ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast hpow
        push_cast at this
        linarith
      rw [Real.log_pow] at h1
      have h2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      have hL0 : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have : ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((L + 1 : ℕ) : ℝ) := by
        nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
      push_cast at h1 this
      linarith
    have hsq : Real.log x ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by
      have := pow_le_pow_left₀ hl0 hlog.le 2
      exact this
    have hA' : A ≤ ((⌈A⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      have := Nat.le_ceil A
      linarith
    have hfin : A * Real.log x ^ 2 ≤ (((⌈A⌉₊ + 1) * (L + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast
      have h0 : (0 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by positivity
      push_cast at hA'
      calc A * Real.log x ^ 2 ≤ A * ((L : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq hA.le
        _ ≤ ((⌈A⌉₊ : ℝ) + 1) * ((L : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right hA' h0
    calc ⌊A * Real.log x ^ 2⌋₊ ≤ ⌊(((⌈A⌉₊ + 1) * (L + 1) ^ 2 : ℕ) : ℝ)⌋₊ := Nat.floor_le_floor hfin
      _ = (⌈A⌉₊ + 1) * (L + 1) ^ 2 := Nat.floor_natCast _
