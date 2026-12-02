import OMAStatements.S_mse_981406
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_981406.main := by
  intro x hx
  have h1 : x ^ 3 = ((7 : ℤ) : ℝ) := by rw [hx]; norm_num
  have h2 : ¬ ∃ y : ℤ, x = y := by
    rintro ⟨y, rfl⟩
    have h3 : y ^ 3 = 7 := by exact_mod_cast hx
    have h4 : ((y ^ 3 : ℤ) : ZMod 9) = ((7 : ℤ) : ZMod 9) := by rw [h3]
    push_cast at h4
    generalize (y : ZMod 9) = z at h4
    revert z h4
    decide
  exact irrational_nrt_of_notint_nrt 3 7 h1 h2 (by norm_num)
