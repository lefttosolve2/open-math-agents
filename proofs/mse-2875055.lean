import OMAStatements.S_mse_2875055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2875055.main := by
  intro v b hv hvb
  have h2 : 2 * v < b := by
    have : ((2 * v : ℕ) : ℝ) < b := by push_cast; linarith
    exact_mod_cast this
  have h2' : 2 * v + 1 ≤ b := h2
  have h3 : 2 * (v : ℝ) + 1 ≤ b := by exact_mod_cast h2'
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr h3)]
