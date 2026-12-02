import OMAStatements.S_mo_474694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474694.main := by
  intro K _ h2 m A h1 h2'
  by_contra hm
  rw [Nat.not_even_iff_odd] at hm
  have e1 : (A * A).det = (-1 : Matrix (Fin m) (Fin m) K).det := by rw [h2']
  have e2 : (A * A.transpose).det = 1 := by rw [h1]; simp
  have e3 : (-1 : Matrix (Fin m) (Fin m) K).det = -1 := by
    have : (-1 : Matrix (Fin m) (Fin m) K) = (-1 : K) • (1 : Matrix (Fin m) (Fin m) K) := by simp
    rw [this, Matrix.det_smul]; simp [hm.neg_one_pow]
  have hd : A.det * A.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose] at e2; exact e2
  rw [Matrix.det_mul, e3, hd] at e1
  apply h2
  have : (1:K) + 1 = 0 := by linear_combination e1
  simpa [one_add_one_eq_two] using this
