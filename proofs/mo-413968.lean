import OMAStatements.S_mo_413968
import Mathlib

open OMA.S_mo_413968


theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ ψ
  refine ⟨fun z => (hφ z).const_mul _, fun z => ?_⟩
  have h1 : Real.exp c * Real.exp (-c/2)^2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show c + (-c/2 + -c/2) = 0 by ring, Real.exp_zero]
  have h2 : ‖((Real.exp (-c/2) : ℝ) : ℂ)‖ = Real.exp (-c/2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [ψ, norm_mul, mul_pow]
  rw [h2, ← mul_assoc, h1, one_mul]
