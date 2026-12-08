import OMAStatements.S_mse_269668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_269668.main := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h (Real.pi / 2)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Real.sin_zero, Real.cos_zero,
    Real.sin_pi_div_two, Real.cos_pi_div_two] at h0 h1
  constructor <;> linarith
