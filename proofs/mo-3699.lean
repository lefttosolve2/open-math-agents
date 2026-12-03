import OMAStatements.S_mo_3699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hc
  refine ⟨?_, ?_⟩
  · have h : Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ)
        = Real.cos (θ - φ) / Real.cos θ := by
      rw [Real.cos_sub]; field_simp
    rw [h]
    exact div_le_div_of_nonneg_right (Real.cos_le_one _) hc.le
  · intro hφ
    have := Real.sin_sq_add_cos_sq φ
    field_simp
    nlinarith

