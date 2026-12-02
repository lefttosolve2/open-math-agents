import OMAStatements.S_mse_1135914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1135914.main := by
  intro x h0 h1
  have hs0 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc0 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hsc := Real.sin_sq_add_cos_sq x
  have hs1 : Real.sin x < 1 := by nlinarith
  have hc1 : Real.cos x < 1 := by nlinarith
  have h5s : Real.sin x ^ 5 < 1 := pow_lt_one₀ hs0.le hs1 (by norm_num)
  have h5c : Real.cos x ^ 5 < 1 := pow_lt_one₀ hc0.le hc1 (by norm_num)
  have h7s : Real.sin x ^ 7 < Real.sin x ^ 2 := by nlinarith [pow_pos hs0 2]
  have h7c : Real.cos x ^ 7 < Real.cos x ^ 2 := by nlinarith [pow_pos hc0 2]
  linarith
