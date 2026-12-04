import OMAStatements.S_mo_413968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ ψ
  have h : Real.exp c * Real.exp (-c / 2) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    have h0 : c + (-c / 2 + -c / 2) = 0 := by ring
    rw [h0, Real.exp_zero]
  refine ⟨hφ.const_mul _, fun z => ?_⟩
  show Real.exp c * ‖(Real.exp (-c / 2) : ℂ) * φ z‖ ^ 2 = ‖φ z‖ ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    ← mul_assoc, h, one_mul]
