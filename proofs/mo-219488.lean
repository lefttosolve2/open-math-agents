import OMAStatements.S_mo_219488
import Mathlib

/-!
# Proof of mo-219488

Computes the squared Frobenius norm of `[symmetricMatrix a b d, ones]` directly
by expanding the `2 × 2` sum via `Fin.sum_univ_two` and `ring`.
-/

open OMA.S_mo_219488

theorem OMA.solution : type_of% @OMA.S_mo_219488.main := by
  intro a b d
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, Matrix.mul_apply]
  simp [symmetricMatrix, ones]
  ring
