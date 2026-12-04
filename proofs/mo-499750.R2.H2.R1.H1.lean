import OMAReductions.R_mo_499750_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_499750_R2_H2_R1.H1 := by
  intro a b ha32 hab
  have ha_pos : (0 : ℝ) < a := by linarith
  have hb_pos : (0 : ℝ) < b := by linarith
  have hexp3 : Real.exp 3 < a := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have he2 : (Real.exp 1) ^ 2 < 9 := by nlinarith
    have hpow : (Real.exp 1) ^ 3 < 27 := by
      calc
        (Real.exp 1) ^ 3 = (Real.exp 1) ^ 2 * Real.exp 1 := by ring
        _ < 9 * 3 := by nlinarith
        _ = 27 := by norm_num
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    linarith
  have hloga : 3 < Real.log a := by
    rw [← Real.exp_lt_exp, Real.exp_log ha_pos]
    exact hexp3
  have hlogb : 3 < Real.log b := lt_of_lt_of_le hloga (Real.log_le_log ha_pos hab)
  have hda : 0 < Real.log a - 11 / 10 := by linarith
  have hdb : 0 < Real.log b - 11 / 10 := by linarith
  have hlog_diff : a * (Real.log b - Real.log a) ≤ b - a := by
    have hexp_sub : Real.log b - Real.log a + 1 ≤ b / a := by
      calc
        Real.log b - Real.log a + 1
          ≤ Real.exp (Real.log b - Real.log a) := Real.add_one_le_exp _
        _ = Real.exp (Real.log b) / Real.exp (Real.log a) := Real.exp_sub _ _
        _ = b / a := by rw [Real.exp_log hb_pos, Real.exp_log ha_pos]
    have hmul := mul_le_mul_of_nonneg_left hexp_sub ha_pos.le
    have hrhs : a * (b / a) = b := mul_div_cancel₀ b ha_pos.ne'
    linarith
  have hscale : b - a ≤ (b - a) * (Real.log a - 11 / 10) := by
    have h1 : (1 : ℝ) ≤ Real.log a - 11 / 10 := by linarith
    have hba : 0 ≤ b - a := by linarith
    nlinarith
  rw [div_le_div_iff₀ hda hdb]
  nlinarith
