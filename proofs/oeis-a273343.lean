import OMAStatements.S_oeis_a273343
import Mathlib

/-!
# Proof of OEIS A273343 recurrence

We prove the linear recurrence for OEIS A273343 by showing that the generating function
`F = (1 - 3*X + X^3 + X^4 + (-1 + X + X^2) * S) * (2 - 2*X)⁻¹`
satisfies the first-order linear differential equation
`X * P * F' + Q * F = 4 * X^4 - 3 * X^5 + 3 * X^6`,
where `P = 1 - 5*X + 5*X^2 + 2*X^3 - X^4 - X^5 - X^6` and
`Q = 2*X - 2*X^2 - 7*X^3 + X^4 + X^5 + 3*X^6`.
Extracting the coefficient of `X^(n + 2)` for `n ≥ 8` yields the recurrence.
-/

namespace OMA.S_oeis_a273343

open PowerSeries

private noncomputable def F_series : PowerSeries ℚ :=
  (1 - 3 * X + X ^ 3 + X ^ 4 + (-1 + X + X ^ 2) * S) * (2 - 2 * X : PowerSeries ℚ)⁻¹

private lemma constantCoeff_R_sub_one : constantCoeff (R - 1) = 0 := by
  simp [R]

private lemma hasSubst_R_sub_one : HasSubst (R - 1) :=
  HasSubst.of_constantCoeff_zero constantCoeff_R_sub_one

private lemma S_sq : S ^ 2 = R := by
  have h1 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = (1 + X : PowerSeries ℚ) := by
    rw [sq, ← PowerSeries.binomialSeries_add]
    have hhalf : (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) := by norm_num
    rw [hhalf, PowerSeries.binomialSeries_nat, pow_one]
  have h2 :
      ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2).subst (R - 1) =
        (C (1 : ℚ) + X : PowerSeries ℚ).subst (R - 1) := by
    simpa only [map_one] using congrArg (subst (R - 1)) h1
  rw [subst_pow hasSubst_R_sub_one, subst_add hasSubst_R_sub_one, subst_C,
      subst_X hasSubst_R_sub_one] at h2
  simpa [S] using h2

private lemma two_R_mul_dS : 2 * R * derivative ℚ S = derivative ℚ R * S := by
  have h1 : derivative ℚ (S ^ 2) = derivative ℚ R := congrArg (derivative ℚ) S_sq
  rw [sq, Derivation.leibniz, smul_eq_mul] at h1
  have h2 : 2 * S * derivative ℚ S = derivative ℚ R := by
    linear_combination h1
  calc
    2 * R * derivative ℚ S = 2 * S ^ 2 * derivative ℚ S := by rw [S_sq]
    _ = (2 * S * derivative ℚ S) * S := by ring
    _ = derivative ℚ R * S := by rw [h2]

private lemma dR_eq : derivative ℚ R = -4 + 4 * X + 4 * X ^ 3 := by
  have hR : R = C 1 - C 4 * X + C 2 * X ^ 2 + X ^ 4 := by
    simp [R, map_ofNat]
  rw [hR]
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    derivative_C, smul_eq_mul]
  simp only [map_ofNat]
  ring

private lemma D_mul_inv : (2 - 2 * X : PowerSeries ℚ) * (2 - 2 * X : PowerSeries ℚ)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [map_ofNat]

private lemma D_mul_F :
    (2 - 2 * X : PowerSeries ℚ) * F_series =
      1 - 3 * X + X ^ 3 + X ^ 4 + (-1 + X + X ^ 2) * S := by
  unfold F_series
  calc
    (2 - 2 * X : PowerSeries ℚ) *
        ((1 - 3 * X + X ^ 3 + X ^ 4 + (-1 + X + X ^ 2) * S) * (2 - 2 * X : PowerSeries ℚ)⁻¹)
      = (1 - 3 * X + X ^ 3 + X ^ 4 + (-1 + X + X ^ 2) * S) *
          ((2 - 2 * X : PowerSeries ℚ) * (2 - 2 * X : PowerSeries ℚ)⁻¹) := by ring
    _ = 1 - 3 * X + X ^ 3 + X ^ 4 + (-1 + X + X ^ 2) * S := by rw [D_mul_inv, mul_one]

private lemma ode_F :
    X * (1 - 5 * X + 5 * X ^ 2 + 2 * X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6) * derivative ℚ F_series +
      (2 * X - 2 * X ^ 2 - 7 * X ^ 3 + X ^ 4 + X ^ 5 + 3 * X ^ 6) * F_series =
      4 * X ^ 4 - 3 * X ^ 5 + 3 * X ^ 6 := by
  set D : PowerSeries ℚ := 2 - 2 * X
  set A : PowerSeries ℚ := 1 - 3 * X + X ^ 3 + X ^ 4
  set B : PowerSeries ℚ := -1 + X + X ^ 2
  set P : PowerSeries ℚ := 1 - 5 * X + 5 * X ^ 2 + 2 * X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6
  set Q : PowerSeries ℚ := 2 * X - 2 * X ^ 2 - 7 * X ^ 3 + X ^ 4 + X ^ 5 + 3 * X ^ 6
  set E : PowerSeries ℚ := 4 * X ^ 4 - 3 * X ^ 5 + 3 * X ^ 6
  have hDF : D * F_series = A + B * S := D_mul_F
  have hdDF : derivative ℚ (D * F_series) = derivative ℚ (A + B * S) :=
    congrArg (derivative ℚ) hDF
  have hdD : derivative ℚ D = -2 := by
    have hD : D = C 2 - C 2 * X := by simp [D, map_ofNat]
    rw [hD]
    simp only [map_sub, Derivation.leibniz, derivative_X, derivative_C, smul_eq_mul]
    simp only [map_ofNat]
    ring
  have hdA : derivative ℚ A = -3 + 3 * X ^ 2 + 4 * X ^ 3 := by
    have hA : A = C 1 - C 3 * X + X ^ 3 + X ^ 4 := by simp [A, map_ofNat]
    rw [hA]
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      derivative_C, smul_eq_mul]
    simp only [map_ofNat]
    ring
  have hdB : derivative ℚ B = 1 + 2 * X := by
    have hB : B = -C 1 + X + X ^ 2 := by simp [B]
    rw [hB]
    simp only [map_add, map_neg, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul]
    ring
  rw [Derivation.leibniz, map_add, Derivation.leibniz, smul_eq_mul, hdD, hdA, hdB] at hdDF
  have hF' :
      2 * R * D ^ 2 * derivative ℚ F_series =
        2 * R * ((-3 + 3 * X ^ 2 + 4 * X ^ 3) * D - A * (-2)) +
          (2 * R * ((1 + 2 * X) * D - B * (-2)) + B * derivative ℚ R * D) * S := by
    linear_combination 2 * R * D * hdDF + 2 * R * 2 * hDF + B * D * two_R_mul_dS
  have hmul :
      2 * R * D ^ 2 * (X * P * derivative ℚ F_series + Q * F_series - E) = 0 := by
    have hstep :
        2 * R * D ^ 2 * (X * P * derivative ℚ F_series + Q * F_series - E) =
          X * P * (2 * R * D ^ 2 * derivative ℚ F_series) +
            2 * R * D * Q * (D * F_series) - 2 * R * D ^ 2 * E := by ring
    rw [hstep, hF', hDF, dR_eq]
    dsimp only [R, D, A, B, P, Q, E]
    ring
  have hunit : IsUnit (2 * R * D ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [R, D, map_ofNat]
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hmul)

private lemma coeff_X_pow_mul_X_dF (j k : ℕ) (hjk : j ≤ k) :
    coeff k (X ^ j * (X * derivative ℚ F_series)) = ((k - j : ℕ) : ℚ) * coeff (k - j) F_series := by
  have h1 : coeff k (X ^ j * (X * derivative ℚ F_series)) =
      coeff (k - j) (X * derivative ℚ F_series) := by
    rw [coeff_X_pow_mul']
    simp [hjk]
  rw [h1]
  cases hk : k - j with
  | zero =>
    simp
  | succ m =>
    rw [show X * derivative ℚ F_series = X ^ 1 * derivative ℚ F_series by simp,
      coeff_X_pow_mul']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.le_add_left, ↓reduceIte,
      coeff_derivative]
    push_cast
    ring

private lemma coeff_X_pow_mul_F (j k : ℕ) (hjk : j ≤ k) :
    coeff k (X ^ j * F_series) = coeff (k - j) F_series := by
  rw [coeff_X_pow_mul']
  simp [hjk]

private lemma a_eq_coeff (m : ℕ) : a m = coeff (m + 2) F_series := rfl

end OMA.S_oeis_a273343

theorem OMA.solution : type_of% @OMA.S_oeis_a273343.main := by
  intro n hn
  open OMA.S_oeis_a273343 PowerSeries in
  have hcoeff := congrArg (coeff (n + 2)) ode_F
  have hRHS : coeff (n + 2) (4 * X ^ 4 - 3 * X ^ 5 + 3 * X ^ 6 : PowerSeries ℚ) = 0 := by
    have hE : (4 * X ^ 4 - 3 * X ^ 5 + 3 * X ^ 6 : PowerSeries ℚ) =
        C 4 * X ^ 4 - C 3 * X ^ 5 + C 3 * X ^ 6 := by simp [map_ofNat]
    rw [hE]
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
    have h4 : n + 2 ≠ 4 := by omega
    have h5 : n + 2 ≠ 5 := by omega
    have h6 : n + 2 ≠ 6 := by omega
    simp [h4, h5, h6]
  rw [hRHS] at hcoeff
  have hLHS :
      X * (1 - 5 * X + 5 * X ^ 2 + 2 * X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6) * derivative ℚ F_series +
        (2 * X - 2 * X ^ 2 - 7 * X ^ 3 + X ^ 4 + X ^ 5 + 3 * X ^ 6) * F_series =
        X ^ 0 * (X * derivative ℚ F_series) - C 5 * (X ^ 1 * (X * derivative ℚ F_series)) +
          C 5 * (X ^ 2 * (X * derivative ℚ F_series)) + C 2 * (X ^ 3 * (X * derivative ℚ F_series)) -
          X ^ 4 * (X * derivative ℚ F_series) - X ^ 5 * (X * derivative ℚ F_series) -
          X ^ 6 * (X * derivative ℚ F_series) +
        C 2 * (X ^ 1 * F_series) - C 2 * (X ^ 2 * F_series) - C 7 * (X ^ 3 * F_series) +
          X ^ 4 * F_series + X ^ 5 * F_series + C 3 * (X ^ 6 * F_series) := by
    simp only [map_ofNat]
    ring
  rw [hLHS] at hcoeff
  simp only [map_add, map_sub, coeff_C_mul,
    coeff_X_pow_mul_X_dF 0 (n + 2) (by omega),
    coeff_X_pow_mul_X_dF 1 (n + 2) (by omega),
    coeff_X_pow_mul_X_dF 2 (n + 2) (by omega),
    coeff_X_pow_mul_X_dF 3 (n + 2) (by omega),
    coeff_X_pow_mul_X_dF 4 (n + 2) (by omega),
    coeff_X_pow_mul_X_dF 5 (n + 2) (by omega),
    coeff_X_pow_mul_X_dF 6 (n + 2) (by omega),
    coeff_X_pow_mul_F 1 (n + 2) (by omega),
    coeff_X_pow_mul_F 2 (n + 2) (by omega),
    coeff_X_pow_mul_F 3 (n + 2) (by omega),
    coeff_X_pow_mul_F 4 (n + 2) (by omega),
    coeff_X_pow_mul_F 5 (n + 2) (by omega),
    coeff_X_pow_mul_F 6 (n + 2) (by omega)] at hcoeff
  have hs0 : n + 2 - 0 = n + 2 := by omega
  have hs1 : n + 2 - 1 = (n - 1) + 2 := by omega
  have hs2 : n + 2 - 2 = (n - 2) + 2 := by omega
  have hs3 : n + 2 - 3 = (n - 3) + 2 := by omega
  have hs4 : n + 2 - 4 = (n - 4) + 2 := by omega
  have hs5 : n + 2 - 5 = (n - 5) + 2 := by omega
  have hs6 : n + 2 - 6 = (n - 6) + 2 := by omega
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6] at hcoeff
  simp only [← a_eq_coeff] at hcoeff
  have hcast1 : (((n - 1) + 2 : ℕ) : ℚ) = (n : ℚ) + 1 := by
    have : (n - 1 : ℕ) + 2 = n + 1 := by omega
    exact_mod_cast this
  have hcast2 : (((n - 2) + 2 : ℕ) : ℚ) = (n : ℚ) := by
    have : (n - 2 : ℕ) + 2 = n := by omega
    exact_mod_cast this
  have hcast3 : (((n - 3) + 2 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    have h1 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    push_cast; linarith
  have hcast4 : (((n - 4) + 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    have h1 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
    push_cast; linarith
  have hcast5 : (((n - 5) + 2 : ℕ) : ℚ) = (n : ℚ) - 3 := by
    have h1 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
    push_cast; linarith
  have hcast6 : (((n - 6) + 2 : ℕ) : ℚ) = (n : ℚ) - 4 := by
    have h1 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
    push_cast; linarith
  rw [hcast1, hcast2, hcast3, hcast4, hcast5, hcast6] at hcoeff
  push_cast at hcoeff
  linear_combination hcoeff
