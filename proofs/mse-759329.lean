import OMAStatements.S_mse_759329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_759329.main := by
  intro x
  rcases le_or_gt x 0 with h | h
  · have : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    linarith
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.log 2 * x := ⟨_, rfl⟩
    rw [← ht]
    have hl : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have he : (2.7 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h1 := Real.add_one_le_exp (t - 1)
    have h2 : Real.exp t = Real.exp (t - 1) * Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp1 := Real.exp_pos 1
    have h3 : t * Real.exp 1 ≤ Real.exp t := by
      rw [h2]
      nlinarith
    have h4 : 1 < Real.log 2 * Real.exp 1 := by nlinarith
    rw [ht] at h3
    nlinarith [mul_pos h (sub_pos.2 h4)]
