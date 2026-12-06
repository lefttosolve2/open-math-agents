import OMAStatements.S_mse_1848908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1848908.main := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_one_div_atTop_nhds_zero_nat
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hd : (0 : ℝ) < (n : ℝ) ^ 3 + 1 := by positivity
    rw [div_le_div_iff₀ hd hn0]
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hn')]
