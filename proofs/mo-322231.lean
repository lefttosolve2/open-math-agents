import OMAStatements.S_mo_322231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro x y
  have hx0 := Int.emod_nonneg x (by norm_num : (5:ℤ) ≠ 0)
  have hx5 := Int.emod_lt_of_pos x (by norm_num : (0:ℤ) < 5)
  have he : (x^2 + 25*y^2) % 5 = ((x%5)^2)%5 := by
    simp [pow_two, Int.add_emod, Int.mul_emod]
  rw [he]
  generalize hr : x%5 = r at *
  interval_cases r <;> norm_num