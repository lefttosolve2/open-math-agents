import OMAStatements.S_mse_1737570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1737570.main := by
  intro x y hx hy
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  constructor
  · intro h
    have h1 : (3 * (x + y) : ℚ) = 2 * x * y := by
      field_simp at h
      linarith
    have h2 : 3 * (x + y) = 2 * x * y := by exact_mod_cast h1
    have h3 : (2 * x - 3) * (2 * y - 3) = 9 := by linarith
    have hb : (2 * x - 3) ∣ 9 := ⟨2 * y - 3, h3.symm⟩
    have hle := Int.le_of_dvd (by norm_num) hb
    have hge := Int.le_of_dvd (by norm_num) (Int.neg_dvd.mpr hb)
    have hl : -3 ≤ x := by omega
    have hu : x ≤ 6 := by omega
    clear hb hle hge
    interval_cases x <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
