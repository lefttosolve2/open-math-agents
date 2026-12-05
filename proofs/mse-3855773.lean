import OMAStatements.S_mse_3855773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3855773.main := by
  intro d hd
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)).mul_left 9)
  have h9 : (d n : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.1 (hd n)
  rw [one_div_pow, mul_one_div]
  exact div_le_div_of_nonneg_right h9 (by positivity)
