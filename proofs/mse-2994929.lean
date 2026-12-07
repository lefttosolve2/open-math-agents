import OMAStatements.S_mse_2994929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2994929.main := by
  have key : ∀ x : ℝ, Real.sin x ≠ 0 → Real.cos x ≠ 0 →
      Real.cos x / Real.sin x - Real.sin x / Real.cos x = 2 * (Real.cos (2 * x) / Real.sin (2 * x)) := by
    intro x hs hc
    have h1 : Real.cos (2 * x) = Real.cos x * Real.cos x - Real.sin x * Real.sin x := by
      rw [Real.cos_two_mul]
      linear_combination Real.sin_sq_add_cos_sq x
    rw [h1, Real.sin_two_mul]
    first | (field_simp; ring) | field_simp
  have hpos : ∀ x : ℝ, 0 < x → x < Real.pi / 2 → Real.sin x ≠ 0 ∧ Real.cos x ≠ 0 := by
    intro x h0 h1
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne',
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩).ne'⟩
  obtain ⟨s16, c16⟩ := hpos (Real.pi / 16) (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨s8, c8⟩ := hpos (Real.pi / 8) (by positivity) (by linarith [Real.pi_pos])
  have k16 := key (Real.pi / 16) s16 c16
  have k8 := key (Real.pi / 8) s8 c8
  have e1 : 2 * (Real.pi / 16) = Real.pi / 8 := by ring
  have e2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [e1] at k16
  rw [e2, Real.cos_pi_div_four, Real.sin_pi_div_four] at k8
  have hsq : Real.sqrt 2 / 2 ≠ 0 := by positivity
  rw [div_self hsq] at k8
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
  linarith
