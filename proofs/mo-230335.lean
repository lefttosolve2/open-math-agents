import OMAStatements.S_mo_230335

namespace OMA.P_mo_230335
open OMA.S_mo_230335 Polynomial

theorem solution : ∀ (P Q : ℤ[X]) (A B : ℤ) (m : ℕ), 0 ≤ A → 0 ≤ B →
    (∀ k, |P.coeff k| ≤ A) → (∀ k, |Q.coeff k| ≤ B) →
    |(P*Q).coeff m| ≤ ((m+1 : ℕ) : ℤ)*A*B := by
  intro P Q A B m hA hB hP hQ
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  have h1 : |∑ k ∈ Finset.range (m + 1), P.coeff k * Q.coeff (m - k)| ≤
      ∑ k ∈ Finset.range (m + 1), |P.coeff k * Q.coeff (m - k)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ k ∈ Finset.range (m + 1), |P.coeff k * Q.coeff (m - k)| ≤
      ∑ _k ∈ Finset.range (m + 1), (A * B) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hP k) (hQ (m - k)) (abs_nonneg _) hA
  have h3 : (∑ _k ∈ Finset.range (m + 1), (A * B)) = ((m + 1 : ℕ) : ℤ) * A * B := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  linarith

end OMA.P_mo_230335

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := OMA.P_mo_230335.solution
