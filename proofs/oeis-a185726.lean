import OMAStatements.S_oeis_a185726
import Mathlib

open OMA.S_oeis_a185726 Polynomial

theorem OMA.a185726_P :
    ((1 - X) ^ 4 * (1 - X ^ 4) : ℚ[X]) =
      1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 + 4 * X ^ 5 - 6 * X ^ 6 + 4 * X ^ 7 - X ^ 8 := by ring

theorem OMA.a185726_A : (annihilator : ℚ[X]) = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4 := by
  unfold annihilator; ring

/-- The first row forces `(1-X)^4 F ≡ 1 - X + 2X² (mod X^10)`; since `S` divides the degree-8
polynomial `(1-X)^4 (1-X^4)`, `S = 1 - X + 2X²`, and then the cofactor `D` would have to satisfy
an inconsistent triangular system. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  rintro ⟨F, D, S, hM, hD, hS⟩
  have hDS : D * S = annihilator * numerator := by
    apply Polynomial.coe_injective (R := ℚ)
    simp only [Polynomial.coe_mul]
    rw [← hS, ← hD]
    ring
  have hF : ∀ j, j < 10 → PowerSeries.coeff j F =
      ([1, 3, 8, 18, 35, 61, 98, 148, 213, 295] : List ℚ).getD j 0 := fun j hj => hM j hj
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF 0 (by norm_num)]; rfl
  have f1 := hF 1 (by norm_num); have f2 := hF 2 (by norm_num); have f3 := hF 3 (by norm_num)
  have f4 := hF 4 (by norm_num); have f5 := hF 5 (by norm_num); have f6 := hF 6 (by norm_num)
  have f7 := hF 7 (by norm_num); have f8 := hF 8 (by norm_num); have f9 := hF 9 (by norm_num)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at f1 f2 f3 f4 f5 f6 f7 f8 f9
  have hSc : ∀ k < 10, S.coeff k = ([1, -1, 2, 0, 0, 0, 0, 0, 0, 0] : List ℚ).getD k 0 := by
    intro k hk
    have h := congrArg (PowerSeries.coeff k) hS
    rw [Polynomial.coeff_coe] at h
    rw [← h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, OMA.a185726_A]
    interval_cases k <;>
      simp [Finset.sum_range_succ, coeff_X_pow, coeff_X, coeff_one, hF0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
        <;> norm_num
  unfold annihilator numerator at hDS
  rw [OMA.a185726_P] at hDS
  have hS0 : S ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hDS
    have := congrArg (Polynomial.coeff · 0) hDS
    simp at this
  have hD0 : D ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hDS
    have := congrArg (Polynomial.coeff · 0) hDS
    simp at this
  have hdeg : D.natDegree + S.natDegree = 8 := by
    rw [← Polynomial.natDegree_mul hD0 hS0, hDS]
    compute_degree!
  have hQ2 : (1 - X + 2 * X ^ 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hSeq : S = 1 - X + 2 * X ^ 2 := by
    ext k
    by_cases hk : k < 10
    · rw [hSc k hk]
      interval_cases k <;> simp [coeff_X, coeff_one, coeff_X_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show S.natDegree < k by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (show (1 - X + 2 * X ^ 2 : ℚ[X]).natDegree < k by omega)]
  rw [hSeq] at hDS hdeg
  have hc := fun k => congrArg (Polynomial.coeff · k) hDS
  have h7 : D.coeff 7 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have e : ∀ k, (D * (1 - X + 2 * X ^ 2)).coeff (k + 2) =
      D.coeff (k + 2) - D.coeff (k + 1) + 2 * D.coeff k := by
    intro k
    rw [show D * (1 - X + 2 * X ^ 2) = D - D * X + C 2 * (D * X ^ 2) by
      simp only [map_ofNat]; ring]
    have hx := coeff_mul_X D (k + 1)
    rw [show k + 1 + 1 = k + 2 from rfl] at hx
    rw [coeff_add, coeff_sub, coeff_C_mul, coeff_mul_X_pow, hx]
  have e0 : (D * (1 - X + 2 * X ^ 2)).coeff 0 = D.coeff 0 := by
    simp [mul_sub, mul_add, coeff_mul_X_pow', ← mul_assoc]
  have e1 : (D * (1 - X + 2 * X ^ 2)).coeff 1 = D.coeff 1 - D.coeff 0 := by
    simp [mul_sub, mul_add, coeff_mul_X_pow', ← mul_assoc]
  have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3; have c4 := hc 4
  have c5 := hc 5; have c6 := hc 6; have c7 := hc 7
  rw [e0] at c0; rw [e1] at c1
  rw [e 0] at c2; rw [e 1] at c3; rw [e 2] at c4; rw [e 3] at c5; rw [e 4] at c6; rw [e 5] at c7
  simp [coeff_X, coeff_one, coeff_X_pow] at c0 c1 c2 c3 c4 c5 c6 c7
  rw [h7] at c7
  linarith
