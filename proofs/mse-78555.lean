import OMAStatements.S_mse_78555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_78555.main := by
  intro n _
  have hz : ((5 * n ^ 3 + 3 * n ^ 5 + 7 * n : ℤ) : ZMod 15) = 0 := by
    push_cast
    generalize (n : ZMod 15) = r
    revert r
    decide
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 15).mp hz
  refine ⟨k, ?_⟩
  have hk' : (5 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 5 + 7 * (n : ℝ)) = 15 * (k : ℝ) := by exact_mod_cast hk
  linear_combination hk' / 15
