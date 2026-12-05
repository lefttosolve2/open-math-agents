import OMAStatements.S_mse_439026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_439026.main := by
  intro k hk
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have hev := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (n : ℝ) ^ k / 2 ^ n < 1 := hN n hn
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_one hp] at h1
  exact_mod_cast h1
