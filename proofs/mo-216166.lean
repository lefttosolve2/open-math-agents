import OMAStatements.S_mo_216166
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by

  intro bracket
  refine ⟨?_, ?_, ?_⟩
  · simp [bracket]
  · first
      | (simp [bracket, Polynomial.derivative_X_sq]; done)
      | (simp [bracket, Polynomial.derivative_X_sq]; ring)
  · first
      | (simp [bracket, Polynomial.derivative_X_sq]; done)
      | (simp [bracket, Polynomial.derivative_X_sq]; ring)
