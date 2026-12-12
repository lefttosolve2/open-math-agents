import OMAStatements.S_mse_2378410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2378410.main := by
  intro f g hfg hgf hf hg h16
  have e : g 4 ^ 3 = 16 := by
    have h1 : f (g 4) = 16 := by rw [hfg 4 (by norm_num)]; norm_num
    have h2 := hgf (g 4) (hg 4 (by norm_num))
    rw [h1, h16] at h2
    linarith
  have key : Real.logb 2 (g 4 ^ 3) = Real.logb 2 16 := by rw [e]
  rw [Real.logb_pow] at key
  have h16' : Real.logb 2 16 = 4 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h16'] at key
  push_cast at key
  linarith
