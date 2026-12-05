import OMAStatements.S_mse_36158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_36158.main := by
  intro a ha
  have hc : Continuous (fun x : ℝ => a * x - Real.cos (Real.pi * x)) := by fun_prop
  have h0 : a * 0 - Real.cos (Real.pi * 0) ≤ 0 := by simp
  have h1 : 0 ≤ a * 1 - Real.cos (Real.pi * 1) := by
    rw [mul_one, mul_one, Real.cos_pi]
    linarith
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨h0, h1⟩
  change a * c - Real.cos (Real.pi * c) = 0 at hc2
  refine ⟨c, ⟨hc1, by linarith⟩, ?_⟩
  rintro y ⟨hy, hy2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hcos : Real.cos (Real.pi * c) < Real.cos (Real.pi * y) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hy.1)
        (mul_le_of_le_one_right Real.pi_pos.le hc1.2) (mul_lt_mul_of_pos_left hlt Real.pi_pos)
    have := mul_lt_mul_of_pos_left hlt ha
    linarith
  · have hcos : Real.cos (Real.pi * y) < Real.cos (Real.pi * c) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hc1.1)
        (mul_le_of_le_one_right Real.pi_pos.le hy.2) (mul_lt_mul_of_pos_left hlt Real.pi_pos)
    have := mul_lt_mul_of_pos_left hlt ha
    linarith
