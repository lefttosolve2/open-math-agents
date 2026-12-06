import OMAStatements.S_mo_362173
import Mathlib

/-!
# Proof of MO 362173: Commutativity of unitriangular 3×3 matrices over ZMod p

Direct entrywise comparison of `U a b c * U x y z` and `U x y z * U a b c`:
the `(0, 2)` entries are `z + a * y + c` and `c + x * b + z`, while all other
entries match identically.
-/

theorem OMA.solution : type_of% @OMA.S_mo_362173.main := by
  intro p a b c x y z
  constructor
  · intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod p) => M 0 2) h
    simp [OMA.S_mo_362173.U, Matrix.mul_apply, Fin.sum_univ_three] at h02
    linear_combination h02
  · intro hxy
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_362173.U, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try rw [hxy]) <;> ring
