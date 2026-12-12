import OMAStatements.S_mse_2384797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2384797.main := by
  refine ⟨24, by norm_num, fun n hn => ?_⟩
  have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp _ hx 4
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  norm_num [Nat.factorial] at h
  nlinarith [h]
