import OMAStatements.S_mo_280634
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_280634.f]
  · simp [OMA.S_mo_280634.f, Polynomial.derivative_mul, Polynomial.derivative_pow]
  · simp [OMA.S_mo_280634.f, Polynomial.derivative_mul, Polynomial.derivative_pow]
    ring
  · simp [OMA.S_mo_280634.f, Polynomial.derivative_mul, Polynomial.derivative_pow]
    ring
