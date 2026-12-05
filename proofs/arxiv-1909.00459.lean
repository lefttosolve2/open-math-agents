import OMAStatements.S_arxiv_1909_00459
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro h
  have h1 := h 3 (by norm_num) 2 2 (by norm_num) (by norm_num)
  unfold OMA.S_arxiv_1909_00459.f at h1
  have e4 : Real.posLog ((2:ℝ) + 2) = 2 * Real.log 2 := by
    rw [Real.posLog_eq_log (by norm_num), show (2:ℝ) + 2 = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have e2 : Real.posLog (2:ℝ) = Real.log 2 := Real.posLog_eq_log (by norm_num)
  rw [e4, e2] at h1
  have e3 : ∀ t : ℝ, t ^ (3:ℝ) = t ^ 3 := fun t => by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [e3, e3] at h1
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  set c := Real.log 2
  have hc0 : 0 < c := by linarith
  have hs1 : (0.33:ℝ) < c ^ 3 := by
    calc (0.33:ℝ) < 0.693 ^ 3 := by norm_num
      _ < c ^ 3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have hs2 : c ^ 3 < 0.34 := by
    calc c ^ 3 < 0.694 ^ 3 := pow_lt_pow_left₀ (by linarith) hc0.le (by norm_num)
      _ < 0.34 := by norm_num
  nlinarith [mul_pos (sub_pos.2 hs1) (sub_pos.2 hs2)]
