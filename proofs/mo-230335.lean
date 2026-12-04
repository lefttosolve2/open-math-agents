import OMAStatements.S_mo_230335

open Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [Polynomial.coeff_mul]
  calc
    |∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, P.coeff ij.1 * Q.coeff ij.2| ≤
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, |P.coeff ij.1 * Q.coeff ij.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, A*B := by
      apply Finset.sum_le_sum
      intro ij hij
      rw [abs_mul]
      exact mul_le_mul (hP _) (hQ _) (abs_nonneg _) hA
    _ = ((m+1 : ℕ) : ℤ)*A*B := by simp [Finset.Nat.card_antidiagonal]; ring