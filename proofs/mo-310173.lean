import OMAStatements.S_mo_310173
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_310173.main := by
  intro n k A B U V hA hC
  have h := Matrix.add_mul_mul_inv_eq_sub (A := A) (U := U) (C := (1 : Matrix (Fin k) (Fin k) ℝ))
    (V := V * B) hA isUnit_one (by rw [inv_one]; exact hC)
  rw [Matrix.mul_one, inv_one] at h
  rw [Matrix.mul_assoc U V B, h]
  simp only [Matrix.mul_assoc]
