import OMAStatements.S_mse_898325
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_898325.main := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ x = t ^ 2 := ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, (Real.sq_sqrt hx.le).symm⟩
  rw [Real.sqrt_sq ht.le]
  have ht0 : t ≠ 0 := ht.ne'
  have key : 2 * t - (3 - 1 / t ^ 2) = (t - 1) ^ 2 * (2 * t + 1) / t ^ 2 := by
    first | (field_simp; ring) | field_simp
  have hpos : 0 ≤ (t - 1) ^ 2 * (2 * t + 1) / t ^ 2 := by positivity
  linarith
