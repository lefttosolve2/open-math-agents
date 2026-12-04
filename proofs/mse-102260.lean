import OMAStatements.S_mse_102260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_102260.main := by
  intro x
  have h5 : (0 : ℝ) < 5 := by norm_num
  have h25 : ∀ y : ℝ, (25 : ℝ) ^ y = (5 : ℝ) ^ y * (5 : ℝ) ^ y := by
    intro y
    rw [show (25 : ℝ) = 5 * 5 by norm_num]
    exact Real.mul_rpow h5.le h5.le
  rw [h25, h25, Real.rpow_sub_one (by norm_num), Real.rpow_add_one (by norm_num)]
  have ht : 0 < (5 : ℝ) ^ x := Real.rpow_pos_of_pos h5 x
  generalize (5 : ℝ) ^ x = t at ht ⊢
  have ht' : t ≠ 0 := ht.ne'
  field_simp
  ring
