import OMAStatements.S_mo_230335
import Mathlib

open OMA.S_mo_230335


theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => A * B) fun x _ => ?_).trans ?_
  · rw [abs_mul]; exact mul_le_mul (hP _) (hQ _) (abs_nonneg _) hA
  · refine le_of_eq ?_
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    ring
