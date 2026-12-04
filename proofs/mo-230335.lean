import OMAStatements.S_mo_230335

open scoped BigOperators
open Finset.HasAntidiagonal

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA _hB hP hQ
  rw [Polynomial.coeff_mul]
  calc
    |∑ i ∈ antidiagonal m, P.coeff i.1 * Q.coeff i.2| ≤
        ∑ i ∈ antidiagonal m, |P.coeff i.1 * Q.coeff i.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ antidiagonal m, A * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hP i.1) (hQ i.2) (abs_nonneg _) hA
    _ = ((m + 1 : ℕ) : ℤ) * A * B := by
      simp only [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_assoc]
