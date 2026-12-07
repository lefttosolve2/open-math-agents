import OMAStatements.S_mse_2489369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2489369.main := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  norm_num at hp1 hp2 he1 he2
  have he0 : (0 : ℝ) < Real.exp 1 ^ 8 := by positivity
  have hpa := pow_lt_pow_left₀ hp1 (by norm_num) (show (9 : ℕ) ≠ 0 by norm_num)
  have hpb := pow_lt_pow_left₀ hp2 (by positivity) (show (9 : ℕ) ≠ 0 by norm_num)
  have hea := pow_lt_pow_left₀ he1 (by norm_num) (show (8 : ℕ) ≠ 0 by norm_num)
  have heb := pow_lt_pow_left₀ he2 (by positivity) (show (8 : ℕ) ≠ 0 by norm_num)
  constructor
  · rw [lt_div_iff₀ he0]
    norm_num at hpa heb ⊢
    nlinarith
  · rw [div_lt_iff₀ he0]
    norm_num at hpb hea ⊢
    nlinarith
