import OMAStatements.S_mse_2783490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2783490.main := by
  intro F _ _ hF x hx0 hx1
  have h3 : x ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one x hx0
    rw [hF] at this
    first | exact this | (norm_num at this; exact this)
  have h4 : (4 : F) = 0 := by
    have := FiniteField.cast_card_eq_zero (K := F)
    rw [hF] at this
    exact_mod_cast this
  have h2 : (2 : F) = 0 := by
    have : (2 : F) * 2 = 0 := by linear_combination h4
    exact mul_self_eq_zero.mp this
  have hq : x ^ 2 + x + 1 = 0 := by
    have hm : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp hm with h | h
    · exact absurd (sub_eq_zero.mp h) hx1
    · exact h
  linear_combination hq - (x + 1) * h2
