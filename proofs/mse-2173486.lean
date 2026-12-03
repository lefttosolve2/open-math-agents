import OMAStatements.S_mse_2173486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2173486.main := by
  rintro ⟨r, h⟩
  have hs : Summable (fun k : ℕ => r ^ k) := h.summable
  have hr : ‖r‖ < 1 := summable_geometric_iff_norm_lt_one.mp hs
  have hg := hasSum_geometric_of_norm_lt_one hr
  have e : (1 : ℝ) / 4 = (1 - r)⁻¹ := h.unique hg
  rw [Real.norm_eq_abs, abs_lt] at hr
  have hpos : 0 < 1 - r := by linarith [hr.2]
  have e2 : (1 - r) * (1 / 4) = 1 := by
    rw [e]
    exact mul_inv_cancel₀ hpos.ne'
  linarith [hr.1]
