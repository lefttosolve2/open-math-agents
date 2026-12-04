import OMAStatements.S_mse_3588455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3588455.main := by
  intro a b c
  have sq : ∀ x : ℤ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    intro x
    have h2 := (Int.mod_modEq x 8).symm.pow 2
    unfold Int.ModEq at h2
    rw [h2]
    have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
    generalize x % 8 = r at h0 h1 ⊢
    interval_cases r <;> norm_num
  have ha := sq a
  have hb := sq b
  have hc := sq c
  generalize (a : ℤ) ^ 2 = A at ha ⊢
  generalize (b : ℤ) ^ 2 = B at hb ⊢
  generalize (c : ℤ) ^ 2 = C at hc ⊢
  omega
