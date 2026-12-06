import OMAStatements.S_mo_3699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  have hn : Real.cos θ ≠ 0 := ne_of_gt hθ
  constructor
  · calc
      Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ) =
          (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) / Real.cos θ := by
            field_simp
      _ ≤ 1 / Real.cos θ := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hθ)
        have h := Real.cos_le_one (θ-φ)
        rw [Real.cos_sub] at h
        exact h
  · intro hφ
    have hnφ : Real.cos φ ≠ 0 := ne_of_gt hφ
    have hs := Real.sin_sq_add_cos_sq φ
    field_simp
    nlinarith