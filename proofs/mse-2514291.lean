import OMAStatements.S_mse_2514291
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2514291.main := by
  intro θ h1 h2
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hcne : Real.cos θ ≠ 0 := hc.ne'
  have hsc := Real.sin_sq_add_cos_sq θ
  have hs : -1 < Real.sin θ := by
    by_contra hn
    push_neg at hn
    nlinarith [Real.neg_one_le_sin θ, Real.sin_le_one θ, mul_pos hc hc, mul_nonneg (by linarith : (0 : ℝ) ≤ -1 - Real.sin θ) (sub_nonneg.2 (Real.sin_le_one θ))]
  have hform : 1 / Real.cos θ + Real.sin θ / Real.cos θ = (1 + Real.sin θ) / Real.cos θ := by ring
  have hu : 0 < (1 + Real.sin θ) / Real.cos θ := div_pos (by linarith) hc
  have h1s : (1 + Real.sin θ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + Real.sin θ).ne'
  have hinv : ((1 + Real.sin θ) / Real.cos θ)⁻¹ = (1 - Real.sin θ) / Real.cos θ := by
    rw [inv_div, div_eq_div_iff h1s hcne]
    linear_combination hsc
  rw [hform, Real.cosh_eq, Real.exp_neg, Real.exp_log hu, hinv]
  field_simp
  ring
