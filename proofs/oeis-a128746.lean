import OMAStatements.S_oeis_a128746

/-!
# A128746: Proof of the conjectured three-term recurrence

We prove that the generating series `G = (2 - 11*X + 11*X^2 + (-2 + 5*X)*S) * 2⁻¹`
satisfies the homogeneous second-order linear differential equation
`(-X * R) * G'' + (2 - 9*X + 5*X^2) * G' + 11 * G = 0`,
where `R = 1 - 6*X + 5*X^2` and `S = (1 + X)^(1/2) ∘ (R - 1)` satisfies `S^2 = R`.
Extracting the coefficient of `X^(n+1)` for `n ≥ 3` yields the conjectured recurrence.
-/

namespace OMA.P_oeis_a128746

open PowerSeries
open OMA.S_oeis_a128746

private lemma d_ofNat (n : ℕ) [n.AtLeastTwo] : derivative ℚ (ofNat(n) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

private lemma hasSubst_R_sub_one : HasSubst (R - 1) := by
  apply HasSubst.of_constantCoeff_zero'
  unfold R
  simp

private lemma S_sq : S * S = R := by
  unfold S
  have h := hasSubst_R_sub_one
  have e : (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) := by norm_num
  rw [← subst_mul h, ← PowerSeries.binomialSeries_add, e, PowerSeries.binomialSeries_nat,
    pow_one, subst_add h, subst_X h, ← coe_substAlgHom h, map_one]
  ring

private lemma R_mul_deriv_S : R * derivative ℚ S = (-3 + 5 * X) * S := by
  have hderiv := congrArg (derivative ℚ) S_sq
  have hR : R = (1 - 6 * X + 5 * X ^ 2 : PowerSeries ℚ) := rfl
  have h2 := S_sq
  rw [hR] at hderiv h2
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    d_ofNat, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at hderiv
  have hmul : (2 : PowerSeries ℚ) * (R * derivative ℚ S) = 2 * ((-3 + 5 * X) * S) := by
    rw [hR]
    linear_combination S * hderiv - (2 * derivative ℚ S) * h2
  have h2_ne : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h0 := congrArg (constantCoeff (R := ℚ)) h
    simp only [map_ofNat, map_zero] at h0
    norm_num at h0
  exact mul_left_cancel₀ h2_ne hmul

private noncomputable def G : PowerSeries ℚ :=
  (2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * (2 : PowerSeries ℚ)⁻¹

private lemma two_mul_G : 2 * G = 2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S := by
  unfold G
  have h2 : constantCoeff (2 : PowerSeries ℚ) ≠ 0 := by
    simp only [map_ofNat]
    norm_num
  calc 2 * ((2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * (2 : PowerSeries ℚ)⁻¹)
      = (2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * ((2 : PowerSeries ℚ)⁻¹ * 2) := by ring
    _ = 2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S := by
        rw [PowerSeries.inv_mul_cancel _ h2, mul_one]

private lemma two_mul_R_mul_deriv_G :
    2 * R * derivative ℚ G =
      (-11 + 88 * X - 187 * X ^ 2 + 110 * X ^ 3) +
      (11 - 55 * X + 50 * X ^ 2) * S := by
  have hderiv := congrArg (derivative ℚ) two_mul_G
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    d_ofNat, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hderiv
  have hS := R_mul_deriv_S
  have hR : R = (1 - 6 * X + 5 * X ^ 2 : PowerSeries ℚ) := rfl
  rw [hR] at hS ⊢
  linear_combination (1 - 6 * X + 5 * X ^ 2) * hderiv + (-2 + 5 * X) * hS

private lemma two_mul_R_sq_mul_deriv2_G :
    2 * R ^ 2 * derivative ℚ (derivative ℚ G) =
      (22 - 264 * X + 1012 * X ^ 2 - 1320 * X ^ 3 + 550 * X ^ 4) +
      (-22 + 210 * X - 450 * X ^ 2 + 250 * X ^ 3) * S := by
  have hderiv := congrArg (derivative ℚ) two_mul_R_mul_deriv_G
  have hR : R = (1 - 6 * X + 5 * X ^ 2 : PowerSeries ℚ) := rfl
  have hG1 := two_mul_R_mul_deriv_G
  have hS := R_mul_deriv_S
  rw [hR] at hderiv hG1 hS ⊢
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    d_ofNat, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at hderiv
  linear_combination
    (1 - 6 * X + 5 * X ^ 2) * hderiv +
    (11 - 55 * X + 50 * X ^ 2) * hS -
    (-6 + 10 * X) * hG1

private lemma ode_G :
    (-X * R) * derivative ℚ (derivative ℚ G) +
    (2 - 9 * X + 5 * X ^ 2) * derivative ℚ G + 11 * G = 0 := by
  have hmul : 2 * R * ((-X * R) * derivative ℚ (derivative ℚ G) +
      (2 - 9 * X + 5 * X ^ 2) * derivative ℚ G + 11 * G) = 0 := by
    have hG2 := two_mul_R_sq_mul_deriv2_G
    have hG1 := two_mul_R_mul_deriv_G
    have hG0 := two_mul_G
    have hR : R = (1 - 6 * X + 5 * X ^ 2 : PowerSeries ℚ) := rfl
    rw [hR] at hG2 hG1 ⊢
    linear_combination (-X) * hG2 + (2 - 9 * X + 5 * X ^ 2) * hG1 +
      11 * (1 - 6 * X + 5 * X ^ 2) * hG0
  have h2R_ne : (2 : PowerSeries ℚ) * R ≠ 0 := by
    intro h
    have h0 := congrArg (constantCoeff (R := ℚ)) h
    simp only [R, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_zero,
      constantCoeff_X] at h0
    norm_num at h0
  exact mul_left_cancel₀ h2R_ne (hmul.trans (mul_zero _).symm)

private lemma coeff_deriv (m : ℕ) (f : PowerSeries ℚ) :
    coeff m (derivative ℚ f) = ((m : ℚ) + 1) * coeff (m + 1) f := by
  rw [coeff_derivative]
  ring

private lemma coeff_deriv2 (m : ℕ) (f : PowerSeries ℚ) :
    coeff m (derivative ℚ (derivative ℚ f)) =
      ((m : ℚ) + 1) * ((m : ℚ) + 2) * coeff (m + 2) f := by
  rw [coeff_deriv, coeff_deriv]
  push_cast
  ring

private lemma coeff_C_X_pow_mul (c : ℚ) (j N m : ℕ) (f : PowerSeries ℚ) (h : N = m + j) :
    coeff N (C c * (X ^ j * f)) = c * coeff m f := by
  subst h
  rw [coeff_C_mul, coeff_X_pow_mul]

theorem main : ∀ n : ℕ, 3 ≤ n →
    (-(n : ℚ) ^ 2 - (n : ℚ) + 2) * a n + (6 * (n : ℚ) ^ 2 - 3 * (n : ℚ) + 2) * a (n - 1)
      + (-5 * (n : ℚ) ^ 2 + 10 * (n : ℚ)) * a (n - 2) = 0 := by
  intro n hn
  have hode :
      C (-1 : ℚ) * (X ^ 1 * derivative ℚ (derivative ℚ G)) +
      C (6 : ℚ) * (X ^ 2 * derivative ℚ (derivative ℚ G)) +
      C (-5 : ℚ) * (X ^ 3 * derivative ℚ (derivative ℚ G)) +
      C (2 : ℚ) * (X ^ 0 * derivative ℚ G) +
      C (-9 : ℚ) * (X ^ 1 * derivative ℚ G) +
      C (5 : ℚ) * (X ^ 2 * derivative ℚ G) +
      C (11 : ℚ) * (X ^ 0 * G) = 0 := by
    have h := ode_G
    have hR : R = (1 - 6 * X + 5 * X ^ 2 : PowerSeries ℚ) := rfl
    rw [hR] at h
    simp only [map_neg, map_one, map_ofNat, pow_zero, pow_one]
    linear_combination h
  have hcoeff := congrArg (coeff (n + 1)) hode
  simp only [map_add, map_zero] at hcoeff
  rw [coeff_C_X_pow_mul (-1) 1 (n + 1) n _ (by omega),
      coeff_C_X_pow_mul 6 2 (n + 1) (n - 1) _ (by omega),
      coeff_C_X_pow_mul (-5) 3 (n + 1) (n - 2) _ (by omega),
      coeff_C_X_pow_mul 2 0 (n + 1) (n + 1) _ (by omega),
      coeff_C_X_pow_mul (-9) 1 (n + 1) n _ (by omega),
      coeff_C_X_pow_mul 5 2 (n + 1) (n - 1) _ (by omega),
      coeff_C_X_pow_mul 11 0 (n + 1) (n + 1) _ (by omega)] at hcoeff
  rw [coeff_deriv2, coeff_deriv2, coeff_deriv2,
      coeff_deriv, coeff_deriv, coeff_deriv] at hcoeff
  have ha0 : coeff (n + 2) G = a n := rfl
  have ha1 : coeff (n - 1 + 2) G = a (n - 1) := rfl
  have ha2 : coeff (n - 2 + 2) G = a (n - 2) := rfl
  have hn1 : n + 1 + 1 = n + 2 := by omega
  have hn2 : n + 1 = n - 1 + 2 := by omega
  have hn3 : n - 1 + 1 = n - 2 + 2 := by omega
  rw [hn1, ha0, ha1, ha2] at hcoeff
  rw [hn2, ha1] at hcoeff
  rw [hn3, ha2] at hcoeff
  have hcast1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hcast2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  push_cast at hcoeff
  rw [hcast1, hcast2] at hcoeff
  linear_combination hcoeff

end OMA.P_oeis_a128746

theorem OMA.solution : type_of% @OMA.S_oeis_a128746.main :=
  OMA.P_oeis_a128746.main
