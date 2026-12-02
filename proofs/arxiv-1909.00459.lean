import OMAStatements.S_arxiv_1909_00459
import Mathlib

open OMA.S_arxiv_1909_00459

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro hmain
  have h := hmain 3 (by norm_num) 2 2 (by norm_num) (by norm_num)
  have e4 : (2 : ℝ) + 2 = 4 := by norm_num
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    have e : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [e, Real.log_pow]
    norm_num
  have hp4 : Real.posLog 4 = 2 * Real.log 2 := by
    rw [Real.posLog_eq_log (by norm_num), hl4]
  have hp2 : Real.posLog 2 = Real.log 2 := Real.posLog_eq_log (by norm_num)
  have hr : ∀ a : ℝ, a ^ (3 : ℝ) = a ^ 3 := fun a => by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold f at h
  rw [e4, hp4, hp2] at h
  simp only [hr] at h
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log 2 := ⟨_, rfl⟩
  rw [← hl] at h hl1 hl2
  have h1 : (0.6931 : ℝ) ^ 3 < l ^ 3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have h2 : l ^ 3 < (0.6932 : ℝ) ^ 3 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have ht_lo : (0.33 : ℝ) < l ^ 3 := by
    norm_num at h1
    linarith
  have ht_hi : l ^ 3 < (0.34 : ℝ) := by
    norm_num at h2
    linarith
  nlinarith [mul_pos (sub_pos.2 ht_lo) (sub_pos.2 ht_hi), h]
