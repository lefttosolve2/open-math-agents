import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1
import Mathlib

namespace Go2

open Real

theorem key : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1.H2 := by
  intro x
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · subst h0
    have : Nat.log2 0 = 0 := by simp [Nat.log2_eq_log_two]
    rw [this]
    norm_num
  · have hx0 : x ≠ 0 := by omega
    set m := Nat.log2 x with hm
    have hm' : m = Nat.log 2 x := by rw [hm, Nat.log2_eq_log_two]
    have h1 : 2 ^ m ≤ x := by rw [hm']; exact Nat.pow_log_le_self 2 hx0
    have h2 : x < 2 ^ (m + 1) := by rw [hm']; exact Nat.lt_pow_succ_log_self (by norm_num) x
    have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hpos
    have h1r : (2 : ℝ) ^ m ≤ (x : ℝ) := by exact_mod_cast h1
    have h2r : ((x + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast h2
    have hx1 : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
    set a := log (x : ℝ) with ha
    set b := log ((x + 1 : ℕ) : ℝ) with hb
    have ha0 : 0 ≤ a := Real.log_nonneg (by exact_mod_cast hpos)
    have hab : a ≤ b := Real.log_le_log hxr (by push_cast; linarith)
    have hbm : b ≤ (m : ℝ) + 1 := by
      have h3 : b ≤ log ((2 : ℝ) ^ (m + 1)) := Real.log_le_log hx1 h2r
      have h4 : log ((2 : ℝ) ^ (m + 1)) = ((m : ℝ) + 1) * log 2 := by
        rw [Real.log_pow]; push_cast; ring
      have h5 : log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; linarith
      have h6 : 0 ≤ log (2 : ℝ) := Real.log_nonneg (by norm_num)
      have h7 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      nlinarith
    have hdiff : b - a ≤ 1 / (x : ℝ) := by
      have h3 : b - a = log (((x + 1 : ℕ) : ℝ) / (x : ℝ)) := by
        rw [Real.log_div hx1.ne' hxr.ne']
      have h4 : log (((x + 1 : ℕ) : ℝ) / (x : ℝ)) ≤ ((x + 1 : ℕ) : ℝ) / (x : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h5 : ((x + 1 : ℕ) : ℝ) / (x : ℝ) - 1 = 1 / (x : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hd2 : b - a ≤ 1 / (2 : ℝ) ^ m := by
      have : 1 / (x : ℝ) ≤ 1 / (2 : ℝ) ^ m := one_div_le_one_div_of_le hp h1r
      linarith
    have hM : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hq : b ^ 2 + a * b + a ^ 2 ≤ 3 * ((m : ℝ) + 1) ^ 2 := by nlinarith
    have hq0 : 0 ≤ b ^ 2 + a * b + a ^ 2 := by positivity
    have hfac : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + a * b + a ^ 2) := by ring
    have hba : 0 ≤ b - a := by linarith
    calc b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + a * b + a ^ 2) := hfac
      _ ≤ (1 / (2 : ℝ) ^ m) * (3 * ((m : ℝ) + 1) ^ 2) :=
          mul_le_mul hd2 hq hq0 (by positivity)
      _ ≤ 10 * ((m : ℝ) + 1) ^ 2 / 2 ^ m := by
          rw [div_mul_eq_mul_div, one_mul]
          apply div_le_div_of_nonneg_right _ hp.le
          nlinarith [sq_nonneg ((m : ℝ) + 1)]

end Go2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1.H2 := by
  exact Go2.key
