import OMAStatements.S_mo_140820
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hC
  have h := Matrix.add_mul_mul_inv_eq_sub (A := A) (U := U) (C := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (V := U.transpose) hA isUnit_one (by rw [inv_one]; exact hC)
  rw [Matrix.mul_one, inv_one] at h
  exact h
