import OMAStatements.S_mse_438362
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_438362.main := by
  have h5 := Real.cos_pi_div_five
  have hsq : Real.cos (Real.pi / 10) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    rw [Real.cos_sq, show 2 * (Real.pi / 10) = Real.pi / 5 by ring, h5]
    ring
  have hpos : 0 < Real.cos (Real.pi / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hR : (Real.sqrt (10 + 2 * Real.sqrt 5) / 4) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hR0 : 0 ≤ Real.sqrt (10 + 2 * Real.sqrt 5) / 4 := by positivity
  exact (pow_left_inj₀ hpos.le hR0 two_ne_zero).mp (hsq.trans hR.symm)
