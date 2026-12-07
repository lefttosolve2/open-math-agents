import OMAStatements.S_mse_1781733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1781733.main := by
  refine ⟨Real.sin_periodic, fun T hT h => ?_⟩
  have h1 := h (Real.pi / 2)
  rw [add_comm, Real.sin_add_pi_div_two, Real.sin_pi_div_two] at h1
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff T).mp h1
  have hpi := Real.pi_pos
  have h0 : (0 : ℝ) < n := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (by linarith : (0 : ℝ) ≤ 2 * Real.pi)]
  have h0' : 0 < n := by exact_mod_cast h0
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  rw [← hn]
  nlinarith [mul_le_mul_of_nonneg_right h1' (by linarith : (0 : ℝ) ≤ 2 * Real.pi)]
