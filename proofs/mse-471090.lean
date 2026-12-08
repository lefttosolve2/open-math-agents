import OMAStatements.S_mse_471090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_471090.main := by
  intro α β hne ha hb x
  have hs : α + β = -8 := by
    have h1 : (α - β) * (α + β + 8) = 0 := by linear_combination ha - hb
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linarith
  have hp : α * β = -5 := by
    have hb' : β = -8 - α := by linarith
    rw [hb']
    linear_combination (-1 : ℝ) * ha
  have hα : α ≠ 0 := by
    rintro rfl
    norm_num at ha
  have hβ : β ≠ 0 := by
    rintro rfl
    norm_num at hb
  have hsum : α / β + β / α = -74 / 5 := by
    rw [div_add_div _ _ hβ hα, div_eq_iff (mul_ne_zero hβ hα)]
    linear_combination (α + β - 8) * hs + 64 / 5 * hp
  have hprod : α / β * (β / α) = 1 := by
    field_simp
  linear_combination (-5 * x) * hsum + 5 * hprod
