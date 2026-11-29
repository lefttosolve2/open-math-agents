import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R3.H1 := by
  intro A B x N hA hB hx hN
  have h1 : (3 : ℝ) ≤ max A 3 * x ^ B := by
    have : (1 : ℝ) ≤ x ^ B := Real.one_le_rpow hx (by linarith)
    nlinarith [le_max_right A 3]
  have h2 : Real.exp 3 ≤ (N : ℝ) := (Real.exp_le_exp.mpr h1).trans hN
  have h3 : (16 : ℝ) < Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ)
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h := Real.exp_one_gt_d9
    rw [e]
    have h' : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    norm_num at h'
    linarith
  have : (16 : ℝ) ≤ N := by linarith
  exact_mod_cast this
