import OMAStatements.S_mse_1607146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1607146.main := by
  intro x y hxy
  have hxy' : (0 : ℝ) ≤ (y : ℝ) + x := by exact_mod_cast (by linarith : (0 : ℤ) ≤ y + x)
  constructor
  · intro h
    have hnn : (0 : ℝ) ≤ (y : ℝ) - x := by
      rw [h]
      exact Real.sqrt_nonneg _
    have hsq : ((y : ℝ) - x) ^ 2 = y + x := by
      rw [h]
      exact Real.sq_sqrt hxy'
    have hsq' : (y - x) ^ 2 = y + x := by exact_mod_cast hsq
    have hnn' : 0 ≤ y - x := by exact_mod_cast hnn
    exact ⟨y - x, hnn', by linear_combination -hsq', by linear_combination -hsq'⟩
  · rintro ⟨t, ht, hx, hy⟩
    have e1 : y - x = t := by linarith
    have e2 : y + x = t ^ 2 := by linarith
    have e1' : (y : ℝ) - x = t := by exact_mod_cast e1
    have e2' : (y : ℝ) + x = (t : ℝ) ^ 2 := by exact_mod_cast e2
    rw [e1', e2', Real.sqrt_sq (by exact_mod_cast ht)]
