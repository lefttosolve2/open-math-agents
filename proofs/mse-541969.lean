import OMAStatements.S_mse_541969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_541969.main := by
  have h := tsum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 3)
    (by rw [Real.norm_eq_abs]; norm_num)
  have e : (fun n : ℕ => (n : ℝ) / 3 ^ n) = fun n : ℕ => (n : ℝ) * (1 / 3) ^ n := by
    funext n
    rw [one_div_pow, div_eq_mul_one_div]
  rw [e, h]
  norm_num
