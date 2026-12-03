import OMAStatements.S_mo_474694
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_474694.main := by
  intro K _ h2 m A hAT hAA
  have hdet1 : A.det * A.det = 1 := by
    have := congrArg Matrix.det hAT
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hdet2 : A.det * A.det = (-1) ^ m := by
    have := congrArg Matrix.det hAA
    rwa [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin] at this
  rw [hdet1] at hdet2
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hdet2
  apply h2
  linear_combination hdet2
