import OMAStatements.S_mse_121076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_121076.main := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
  have hlog : 1 / ((n : ℝ) + 1) < Real.log (1 + 1 / (n : ℝ)) := by
    have h1 : (0 : ℝ) < n / (n + 1) := by positivity
    have h2 : (n : ℝ) / (n + 1) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (by positivity)] at h
      linarith
    have h3 := Real.log_lt_sub_one_of_pos h1 h2
    have h4 : (1 + 1 / (n : ℝ)) = ((n : ℝ) / (n + 1))⁻¹ := by
      rw [inv_div]
      field_simp
    have h5 : (n : ℝ) / (n + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [h4, Real.log_inv]
    linarith
  have key : 1 < ((n : ℝ) + 1) * Real.log (1 + 1 / (n : ℝ)) := by
    rw [div_lt_iff₀ (by positivity)] at hlog
    linarith
  show Real.exp 1 < (1 + 1 / (n : ℝ)) ^ (n + 1)
  calc Real.exp 1 < Real.exp (((n : ℝ) + 1) * Real.log (1 + 1 / (n : ℝ))) := Real.exp_lt_exp.mpr key
    _ = (1 + 1 / (n : ℝ)) ^ (n + 1) := by
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ← Real.log_pow, Real.exp_log (pow_pos hb0 _)]
