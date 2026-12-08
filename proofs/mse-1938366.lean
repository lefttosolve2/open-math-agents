import OMAStatements.S_mse_1938366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1938366.main := by
  intro F _ _ a b ha hb
  classical
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by ring⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb ⟨0, by ring⟩
  have h1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have h2 := quadraticChar_neg_one_iff_not_isSquare.mpr hb
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0), map_mul, h1, h2]
  norm_num
