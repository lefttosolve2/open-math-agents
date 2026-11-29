import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! # Numerical margin for the even benchmark -/

-- Credit: @carterleffen

open Filter Finset Real
open scoped Classical

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro t ht hu
  have he := Real.exp_one_lt_d9
  have hg : (exp eulerMascheroniConstant)^3 ≤ (exp 1)^2 := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hex : exp eulerMascheroniConstant ≤ 39/20 := by
    have hpow := pow_le_pow_left₀ (exp_pos 1).le he.le 2
    by_contra! H
    have H' := pow_lt_pow_left₀ H (by norm_num : (0:ℝ)≤39/20) (by decide : 3≠0)
    nlinarith
  have hl₁ := log_le_log (by norm_num : (0:ℝ)<6/5)
    (by norm_num : (6/5:ℝ) ≤ (1+23/2000)^16)
  rw [Real.log_pow] at hl₁
  have hl₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+23/2000)
  have ht' : 0<t-1 := by linarith
  have hl₃ := log_le_sub_one_of_pos (div_pos ht' (by norm_num : (0:ℝ)<6/5))
  rw [log_div ht'.ne' (by norm_num)] at hl₃
  have ha : 0 ≤ log (t-1) := log_nonneg (by linarith)
  have hm := mul_le_mul_of_nonneg_right hex ha
  have h : 2*exp eulerMascheroniConstant*log (t-1)/t ≤ 33/100-1/500 :=
    (div_le_iff₀ (show 0<t by linarith)).mpr (by linarith)
  linarith
