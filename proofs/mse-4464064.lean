import OMAStatements.S_mse_4464064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4464064.main := by
  intro a h0 h
  have hf : ∀ n, a n = 2 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ k ih => rw [h k, ih]; ring
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  have h2 := hg.const_sub 2
  rw [sub_zero] at h2
  exact h2.congr (fun n => (hf n).symm)
