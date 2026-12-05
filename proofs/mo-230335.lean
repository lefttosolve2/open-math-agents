import OMAStatements.S_mo_230335
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [Polynomial.coeff_mul]
  calc |∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, P.coeff x.1 * Q.coeff x.2|
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, |P.coeff x.1 * Q.coeff x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, A * B := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hP _) (hQ _) (abs_nonneg _) hA
    _ = ((m + 1 : ℕ) : ℤ) * A * B := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_assoc]
