import OMAStatements.S_mse_176625
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_176625.main := by
  rintro n _ ⟨r, rfl⟩ hodd ⟨x, y, _, _, h⟩
  have hr : (r + r) / 2 = r := by omega
  rw [hr] at hodd
  obtain ⟨s, rfl⟩ := hodd
  have sq : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    have e := (Int.mul_ediv_add_emod z 4).symm
    have h0 := Int.emod_nonneg z (by norm_num : (4 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 4)
    generalize z % 4 = t at e h0 h1
    generalize z / 4 = q at e
    subst e
    interval_cases t <;> ring_nf <;> omega
  have hx := sq x
  have hy := sq y
  omega
