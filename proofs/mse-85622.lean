import OMAStatements.S_mse_85622
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_85622.main := by
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨_, 1, one_pos, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le_one x) hx.le]
  · intro w hw
    obtain ⟨N, hN⟩ := exists_nat_gt (w / (1 - w))
    have h1w : 0 < 1 - w := by linarith
    rw [div_lt_iff₀ h1w] at hN
    have hpi := Real.pi_pos
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hx0 : 0 < Real.pi / 2 + N * (2 * Real.pi) := by positivity
    refine ⟨_, ⟨Real.pi / 2 + N * (2 * Real.pi), hx0, rfl⟩, ?_⟩
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one, lt_div_iff₀ (by linarith)]
    have hxN : (N : ℝ) ≤ Real.pi / 2 + N * (2 * Real.pi) := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_right hxN h1w.le]
