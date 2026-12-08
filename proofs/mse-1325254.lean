import OMAStatements.S_mse_1325254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1325254.main := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by
    first
    | norm_num
    | (rw [Real.norm_eq_abs]; norm_num))
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 := by norm_num
  rw [e] at h
  have e2 : (fun k : ℕ => (k : ℝ) / 2 ^ k) = fun n : ℕ => (n : ℝ) * (1 / 2) ^ n := by
    funext k
    rw [one_div_pow, mul_one_div]
  rw [e2]
  exact h
