import OMAStatements.S_mo_310173
import Mathlib

/-!
The Woodbury identity of Mathlib with C = 1 (a k by k identity) and the factor V * B
in place of V; the identity inverse is rewritten with inv_one and the products are
reassociated.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310173.main := by
  intro n k A B U V hA hW
  have h := Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix (Fin k) (Fin k) ℝ) (V * B) hA
    isUnit_one (by rw [inv_one]; exact hW)
  rw [inv_one, Matrix.mul_one] at h
  rw [Matrix.mul_assoc U V B, h]
  simp only [Matrix.mul_assoc]
