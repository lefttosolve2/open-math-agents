import OMAStatements.S_mo_218699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  dsimp
  constructor
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_succ, Matrix.vecHead, Matrix.vecTail] <;> ring
  · intro k
    ring
