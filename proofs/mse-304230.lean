import OMAStatements.S_mse_304230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_304230.main := by
  intro x y hx hy
  have hxq : (x : ℚ) ≠ 0 := by positivity
  have hyq : (y : ℚ) ≠ 0 := by positivity
  rw [div_add_div _ _ hxq hyq, div_eq_one_iff_eq (mul_ne_zero hxq hyq)]
  constructor
  · intro h
    have h' : 2 * y + x * 3 = x * y := by exact_mod_cast h
    have hz : ((x : ℤ) - 2) * ((y : ℤ) - 3) = 6 := by
      have : (2 * y + x * 3 : ℤ) = x * y := by exact_mod_cast h'
      linear_combination -this
    have d1 : ((x : ℤ) - 2) ∣ 6 := ⟨(y : ℤ) - 3, hz.symm⟩
    have d2 : ((y : ℤ) - 3) ∣ 6 := ⟨(x : ℤ) - 2, by rw [mul_comm]; exact hz.symm⟩
    have b1 := Int.le_of_dvd (by norm_num) d1
    have b2 := Int.le_of_dvd (by norm_num) d2
    have hx8 : x ≤ 8 := by omega
    have hy9 : y ≤ 9 := by omega
    clear d1 d2 b1 b2 hz h hxq hyq
    interval_cases x <;> interval_cases y <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
