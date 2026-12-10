import OMAStatements.S_mo_265658
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_265658.main := by
  intro k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ((k : ℝ) + 1) ^ ((2 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ ((281 : ℝ) / 100) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_natCast] at h1
  nlinarith
