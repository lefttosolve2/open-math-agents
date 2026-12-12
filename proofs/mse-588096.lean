import OMAStatements.S_mse_588096
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_588096.main := by
  intro x y z h
  have hz : (x : ZMod 3) = y ∧ (y : ZMod 3) = z := by
    have h' := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at h'
    generalize (x : ZMod 3) = a at h' ⊢
    generalize (y : ZMod 3) = b at h' ⊢
    generalize (z : ZMod 3) = c at h' ⊢
    revert a b c
    decide
  have d1 : (3 : ℤ) ∣ x - y := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) 3).mp (by push_cast; rw [hz.1, sub_self])
    exact_mod_cast this
  have d2 : (3 : ℤ) ∣ y - z := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - z) 3).mp (by push_cast; rw [hz.2, sub_self])
    exact_mod_cast this
  have d3 : (3 : ℤ) ∣ z - x := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (z - x) 3).mp (by push_cast; rw [← hz.2, ← hz.1, sub_self])
    exact_mod_cast this
  have e : (27 : ℤ) = 3 * 3 * 3 := by norm_num
  rw [← h, e]
  exact mul_dvd_mul (mul_dvd_mul d1 d2) d3
