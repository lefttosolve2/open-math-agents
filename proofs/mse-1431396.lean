import OMAStatements.S_mse_1431396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1431396.main := by
  rintro a ⟨x, rfl⟩ ⟨y, hy⟩
  have s4 : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    have e := (Int.mul_ediv_add_emod x 4).symm
    have h := Int.emod_nonneg x (by norm_num : (4 : ℤ) ≠ 0)
    have h' := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 4)
    generalize x % 4 = t at e h h'
    generalize x / 4 = q at e
    subst e
    interval_cases t <;> ring_nf <;> omega
  have s9 : x ^ 2 % 9 = 0 ∨ x ^ 2 % 9 = 1 ∨ x ^ 2 % 9 = 4 ∨ x ^ 2 % 9 = 7 := by
    have e := (Int.mul_ediv_add_emod x 9).symm
    have h := Int.emod_nonneg x (by norm_num : (9 : ℤ) ≠ 0)
    have h' := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 9)
    generalize x % 9 = t at e h h'
    generalize x / 9 = q at e
    subst e
    interval_cases t <;> ring_nf <;> omega
  have c9 : y ^ 3 % 9 = 0 ∨ y ^ 3 % 9 = 1 ∨ y ^ 3 % 9 = 8 := by
    have e := (Int.mul_ediv_add_emod y 9).symm
    have h := Int.emod_nonneg y (by norm_num : (9 : ℤ) ≠ 0)
    have h' := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 9)
    generalize y % 9 = t at e h h'
    generalize y / 9 = q at e
    subst e
    interval_cases t <;> ring_nf <;> omega
  omega
