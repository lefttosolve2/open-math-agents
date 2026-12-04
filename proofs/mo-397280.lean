import OMAStatements.S_mo_397280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x h n
  induction n with
  | zero =>
    rw [pow_zero]
    constructor <;> linarith
  | succ k ih =>
    have h1 := Real.sin_sq_le_one (Real.pi * (θ k + x k / 2))
    have h0 := sq_nonneg (Real.sin (Real.pi * (θ k + x k / 2)))
    rw [h k, pow_succ]
    constructor
    · linarith [ih.1]
    · linarith [ih.2]
