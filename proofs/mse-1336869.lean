import OMAStatements.S_mse_1336869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1336869.main := by
  intro p hp h3
  haveI := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℤ) : ZMod p) = 0 := by
      push_cast
      exact h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h'
    have := Int.le_of_dvd (by norm_num) hd
    omega
  refine ⟨2, h2, ?_⟩
  intro h
  have h4 := mul_inv_cancel₀ h2
  rw [h] at h4
  have h5 : ((3 : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination h4
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h5
  have := Int.le_of_dvd (by norm_num) hd
  omega
