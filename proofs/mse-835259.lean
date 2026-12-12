import OMAStatements.S_mse_835259
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_835259.main := by
  intro x h0 h
  have hx : ∀ n, x n = 4 + 4 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih => rw [h n, ih, pow_succ]; ring
  have ht : Filter.Tendsto (fun n : ℕ => 4 + 4 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds (4 + 4 * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 4)
  rw [mul_zero, add_zero] at ht
  exact ht.congr (fun n => (hx n).symm)
