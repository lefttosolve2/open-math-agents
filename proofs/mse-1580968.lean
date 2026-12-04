import OMAStatements.S_mse_1580968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1580968.main := by
  intro a h1 h2
  have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ a)
  have hlt : Real.sqrt (a : ℝ) < Real.sqrt 2 := Real.sqrt_lt_sqrt ha (by exact_mod_cast h2)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hlt
  have hsa : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := le_trans hsa hb1.le
  refine ⟨b, ?_, ?_⟩
  · have h3 := mul_self_lt_mul_self hsa hb1
    rw [Real.mul_self_sqrt ha] at h3
    have h4 : (a : ℝ) < ((b ^ 2 : ℚ) : ℝ) := by
      push_cast
      nlinarith [h3]
    exact_mod_cast h4
  · have h3 := mul_self_lt_mul_self hb0 hb2
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h3
    have h4 : ((b ^ 2 : ℚ) : ℝ) < ((2 : ℚ) : ℝ) := by
      push_cast
      nlinarith [h3]
    exact_mod_cast h4
