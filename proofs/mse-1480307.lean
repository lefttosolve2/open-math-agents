import OMAStatements.S_mse_1480307
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1480307.main := by
  rintro ⟨m, n, h⟩
  have sq : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have h2 := (Int.mod_modEq x 4).symm.pow 2
    unfold Int.ModEq at h2
    rw [h2]
    have h0 : 0 ≤ x % 4 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 4 < 4 := Int.emod_lt_of_pos x (by norm_num)
    generalize x % 4 = r at h0 h1 ⊢
    interval_cases r <;> norm_num
  have hm := sq m
  have hn := sq n
  generalize m ^ 2 = A at hm h
  generalize n ^ 2 = B at hn h
  omega
