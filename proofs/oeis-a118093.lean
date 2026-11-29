import OMAStatements.S_oeis_a118093
import Mathlib

/-!
# Proof of the OEIS A118093 Recurrence

We prove R. J. Mathar's conjectured second-order linear recurrence with polynomial
coefficients for OEIS A118093 (rooted hypermaps on the torus with n darts) for all
n >= 6.

## Proof Strategy

Let R = 1 - 8 * X and S = (1 + X)^(1/2) evaluated at R - 1 in PowerSeries ℚ.
1. Using the multiplicative property of binomialSeries, we show S^2 = R.
2. Differentiating S^2 = R yields the first-order ODE R * S' = -4 * S.
3. For the generating function G = N * D^(-1) with D = 8 - 56 * X - 64 * X^2
   and N = 1 - 7 * X + 4 * X^2 + (-1 + 3 * X) * S, differentiating D * G = N twice
   and eliminating S' via R * S' = -4 * S yields the exact second-order linear ODE
     P2 * G'' + P1 * G' + P0 * G = -6 * X^3
   where
     P2 = 5 * X^2 - 75 * X^3 + 240 * X^4 + 320 * X^5,
     P1 = -12 * X + 90 * X^2 - 36 * X^3 + 672 * X^4,
     P0 = 168 * X^2 + 96 * X^3.
4. Extracting the coefficient of X^n for n >= 6 gives the conjectured recurrence
   directly, since coeff n (-6 * X^3) = 0 for n >= 6.
-/

namespace OMA.A118093Proof

open PowerSeries OMA.S_oeis_a118093
open scoped PowerSeries

private noncomputable def D : ℚ⟦X⟧ := 8 - 56 * X - 64 * X ^ 2

private noncomputable def N : ℚ⟦X⟧ := 1 - 7 * X + 4 * X ^ 2 + (-1 + 3 * X) * S

private noncomputable def G : ℚ⟦X⟧ := N * D⁻¹

private lemma a_eq_coeff_G (n : ℕ) : a n = coeff n G := rfl

private lemma dX_C_mul (c : ℚ) (f : ℚ⟦X⟧) : d⁄dX ℚ (C c * f) = C c * d⁄dX ℚ f := by
  rw [Derivation.leibniz, derivative_C]
  simp

private lemma dX_X_sq : d⁄dX ℚ (X ^ 2 : ℚ⟦X⟧) = 2 * X := by
  rw [pow_two, Derivation.leibniz, derivative_X]
  ring

private lemma S_sq : S ^ 2 = R := by
  have hh : HasSubst (R - 1 : ℚ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp [R])
  change (subst (R - 1) (binomialSeries ℚ (1 / 2 : ℚ))) ^ 2 = R
  rw [← subst_pow hh, pow_two, ← binomialSeries_add]
  norm_num only [show (1 / 2 + 1 / 2 : ℚ) = 1 by norm_num]
  rw [show (1 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat, pow_one, subst_add hh]
  have hone : subst (R - 1) (1 : ℚ⟦X⟧) = 1 := by
    rw [← coe_substAlgHom (R := ℚ) hh]
    exact map_one _
  rw [hone, subst_X hh]
  ring

private lemma dX_R : d⁄dX ℚ R = -8 := by
  unfold R
  rw [map_sub, Derivation.map_one_eq_zero, show (8 : ℚ⟦X⟧) = C 8 from rfl,
    dX_C_mul, derivative_X]
  ring

private lemma R_mul_dX_S : R * d⁄dX ℚ S = -4 * S := by
  have h1 : d⁄dX ℚ (S ^ 2) = d⁄dX ℚ R := congrArg (d⁄dX ℚ) S_sq
  rw [pow_two, Derivation.leibniz, dX_R] at h1
  have h2 : 2 * R * d⁄dX ℚ S = -8 * S := by
    have := congrArg (· * S) h1
    dsimp at this
    have hsq : S * S = R := by rw [← pow_two, S_sq]
    linear_combination this - 2 * d⁄dX ℚ S * hsq
  have h3 : (2 : ℚ⟦X⟧) * (R * d⁄dX ℚ S + 4 * S) = 0 := by
    linear_combination h2
  have h2ne : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [map_ofNat] at this
  have h4 : R * d⁄dX ℚ S + 4 * S = 0 := (mul_eq_zero.mp h3).resolve_left h2ne
  linear_combination h4

private lemma D_mul_G : D * G = N := by
  unfold G
  have hD : constantCoeff D ≠ 0 := by
    unfold D
    simp [map_ofNat]
  rw [mul_comm N D⁻¹, ← mul_assoc, PowerSeries.mul_inv_cancel D hD, one_mul]

private lemma dX_D : d⁄dX ℚ D = -56 - 128 * X := by
  unfold D
  rw [map_sub, map_sub, show (8 : ℚ⟦X⟧) = C 8 from rfl, derivative_C,
    show (56 : ℚ⟦X⟧) = C 56 from rfl, dX_C_mul, derivative_X,
    show (64 : ℚ⟦X⟧) = C 64 from rfl, dX_C_mul, dX_X_sq]
  simp only [map_ofNat]
  ring

private lemma dX2_D : d⁄dX ℚ (d⁄dX ℚ D) = -128 := by
  rw [dX_D, map_sub, map_neg, show (56 : ℚ⟦X⟧) = C 56 from rfl, derivative_C,
    show (128 : ℚ⟦X⟧) = C 128 from rfl, dX_C_mul, derivative_X]
  simp only [map_ofNat]
  ring

private lemma dX_N :
    d⁄dX ℚ N = -7 + 8 * X + 3 * S + (-1 + 3 * X) * d⁄dX ℚ S := by
  unfold N
  rw [map_add, map_add, map_sub, Derivation.map_one_eq_zero,
    show (7 : ℚ⟦X⟧) = C 7 from rfl, dX_C_mul, derivative_X,
    show (4 : ℚ⟦X⟧) = C 4 from rfl, dX_C_mul, dX_X_sq,
    Derivation.leibniz, map_add, map_neg, Derivation.map_one_eq_zero,
    show (3 : ℚ⟦X⟧) = C 3 from rfl, dX_C_mul, derivative_X]
  simp only [map_ofNat]
  ring

private lemma R_mul_dX_N :
    R * d⁄dX ℚ N = (-7 + 64 * X - 64 * X ^ 2) + (7 - 36 * X) * S := by
  have h := congrArg (R * ·) dX_N
  have hR : R = 1 - 8 * X := rfl
  linear_combination h + (-1 + 3 * X) * R_mul_dX_S + (-7 + 8 * X + 3 * S) * hR

private lemma R2_mul_dX2_N :
    R ^ 2 * d⁄dX ℚ (d⁄dX ℚ N) =
      (8 - 128 * X + 512 * X ^ 2) + (-8 + 144 * X) * S := by
  have h1 := congrArg (d⁄dX ℚ) R_mul_dX_N
  rw [Derivation.leibniz, dX_R] at h1
  have hrhs :
      d⁄dX ℚ ((-7 + 64 * X - 64 * X ^ 2) + (7 - 36 * X) * S) =
        (64 - 128 * X) + (-36) * S + (7 - 36 * X) * d⁄dX ℚ S := by
    rw [map_add, map_sub, map_add, map_neg, show (7 : ℚ⟦X⟧) = C 7 from rfl, derivative_C,
      show (64 : ℚ⟦X⟧) = C 64 from rfl, dX_C_mul, derivative_X,
      dX_C_mul, dX_X_sq,
      Derivation.leibniz, map_sub, derivative_C,
      show (36 : ℚ⟦X⟧) = C 36 from rfl, dX_C_mul, derivative_X]
    simp only [map_ofNat]
    ring
  rw [hrhs] at h1
  have h2 := congrArg (R * ·) h1
  have hR : R = 1 - 8 * X := rfl
  linear_combination h2 + 8 * R_mul_dX_N + (7 - 36 * X) * R_mul_dX_S
    + (64 - 128 * X - 36 * S) * hR

private lemma G_ode :
    (5 * X ^ 2 - 75 * X ^ 3 + 240 * X ^ 4 + 320 * X ^ 5) * d⁄dX ℚ (d⁄dX ℚ G)
      + (-12 * X + 90 * X ^ 2 - 36 * X ^ 3 + 672 * X ^ 4) * d⁄dX ℚ G
      + (168 * X ^ 2 + 96 * X ^ 3) * G = -6 * X ^ 3 := by
  have hDG := D_mul_G
  have h1 : d⁄dX ℚ D * G + D * d⁄dX ℚ G = d⁄dX ℚ N := by
    have := congrArg (d⁄dX ℚ) hDG
    rw [Derivation.leibniz] at this
    linear_combination this
  have h2 : d⁄dX ℚ (d⁄dX ℚ D) * G + 2 * d⁄dX ℚ D * d⁄dX ℚ G
      + D * d⁄dX ℚ (d⁄dX ℚ G) = d⁄dX ℚ (d⁄dX ℚ N) := by
    have := congrArg (d⁄dX ℚ) h1
    rw [map_add, Derivation.leibniz, Derivation.leibniz] at this
    linear_combination this
  have hR : R = 1 - 8 * X := rfl
  have hD : D = 8 - 56 * X - 64 * X ^ 2 := rfl
  have hN : N = 1 - 7 * X + 4 * X ^ 2 + (-1 + 3 * X) * S := rfl
  have hM1 : R * D ^ 2 * d⁄dX ℚ G = D * (R * d⁄dX ℚ N) - R * d⁄dX ℚ D * N := by
    linear_combination R * D * h1 - R * d⁄dX ℚ D * hDG
  have hM2 : R ^ 2 * D ^ 3 * d⁄dX ℚ (d⁄dX ℚ G) =
      D ^ 2 * (R ^ 2 * d⁄dX ℚ (d⁄dX ℚ N))
        - 2 * R * d⁄dX ℚ D * (R * D ^ 2 * d⁄dX ℚ G)
        - R ^ 2 * D * d⁄dX ℚ (d⁄dX ℚ D) * N := by
    linear_combination R ^ 2 * D ^ 2 * h2 - R ^ 2 * D * d⁄dX ℚ (d⁄dX ℚ D) * hDG
  let P2 : ℚ⟦X⟧ := 5 * X ^ 2 - 75 * X ^ 3 + 240 * X ^ 4 + 320 * X ^ 5
  let P1 : ℚ⟦X⟧ := -12 * X + 90 * X ^ 2 - 36 * X ^ 3 + 672 * X ^ 4
  let P0 : ℚ⟦X⟧ := 168 * X ^ 2 + 96 * X ^ 3
  have hbig : R ^ 2 * D ^ 3 * (P2 * d⁄dX ℚ (d⁄dX ℚ G) + P1 * d⁄dX ℚ G + P0 * G + 6 * X ^ 3) = 0 := by
    have hstep :
        R ^ 2 * D ^ 3 * (P2 * d⁄dX ℚ (d⁄dX ℚ G) + P1 * d⁄dX ℚ G + P0 * G + 6 * X ^ 3) =
          P2 * (R ^ 2 * D ^ 3 * d⁄dX ℚ (d⁄dX ℚ G))
            + P1 * R * D * (R * D ^ 2 * d⁄dX ℚ G)
            + P0 * R ^ 2 * D ^ 2 * (D * G)
            + 6 * X ^ 3 * R ^ 2 * D ^ 3 := by ring
    rw [hstep, hM2, hM1, hDG, R2_mul_dX2_N, R_mul_dX_N, dX2_D, dX_D, hR, hD, hN]
    dsimp [P2, P1, P0]
    ring
  have hRne : R ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [R] at this
  have hDne : D ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [D, map_ofNat] at this
  have hRDne : R ^ 2 * D ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hRne) (pow_ne_zero 3 hDne)
  have hzero : P2 * d⁄dX ℚ (d⁄dX ℚ G) + P1 * d⁄dX ℚ G + P0 * G + 6 * X ^ 3 = 0 :=
    (mul_eq_zero.mp hbig).resolve_left hRDne
  linear_combination hzero

private lemma coeff_X_pow_mul_d2 (n k : ℕ) (hk : k ≤ n) (f : ℚ⟦X⟧) :
    coeff n (X ^ k * d⁄dX ℚ (d⁄dX ℚ f)) =
      ((n - k : ℕ) + 1 : ℚ) * ((n - k : ℕ) + 2 : ℚ) * coeff (n - k + 2) f := by
  rw [mul_comm, PowerSeries.coeff_mul_X_pow', if_pos hk,
    PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  push_cast
  ring

private lemma coeff_X_pow_mul_d1 (n k : ℕ) (hk : k ≤ n) (f : ℚ⟦X⟧) :
    coeff n (X ^ k * d⁄dX ℚ f) =
      ((n - k : ℕ) + 1 : ℚ) * coeff (n - k + 1) f := by
  rw [mul_comm, PowerSeries.coeff_mul_X_pow', if_pos hk, PowerSeries.coeff_derivative]
  ring

private lemma coeff_X_pow_mul_d0 (n k : ℕ) (hk : k ≤ n) (f : ℚ⟦X⟧) :
    coeff n (X ^ k * f) = coeff (n - k) f := by
  rw [mul_comm, PowerSeries.coeff_mul_X_pow', if_pos hk]

private lemma coeff_C_mul_eq (c : ℚ) (n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (C c * f) = c * coeff n f := by
  simp

theorem main_proof : ∀ n : ℕ, 6 ≤ n →
    (5 * (n : ℚ) ^ 2 - 17 * (n : ℚ)) * a n
      + (-75 * (n : ℚ) ^ 2 + 315 * (n : ℚ) - 240) * a (n - 1)
      + (240 * (n : ℚ) ^ 2 - 1236 * (n : ℚ) + 1680) * a (n - 2)
      + (320 * (n : ℚ) ^ 2 - 1568 * (n : ℚ) + 1920) * a (n - 3) = 0 := by
  intro n hn
  have h := congrArg (coeff n) G_ode
  have hrhs : coeff n (-6 * X ^ 3 : ℚ⟦X⟧) = 0 := by
    rw [show (-6 * X ^ 3 : ℚ⟦X⟧) = C (-6) * X ^ 3 by simp [map_ofNat],
      coeff_C_mul_eq, coeff_X_pow, if_neg (by omega), mul_zero]
  rw [hrhs] at h
  have hexp :
      (5 * X ^ 2 - 75 * X ^ 3 + 240 * X ^ 4 + 320 * X ^ 5) * d⁄dX ℚ (d⁄dX ℚ G)
        + (-12 * X + 90 * X ^ 2 - 36 * X ^ 3 + 672 * X ^ 4) * d⁄dX ℚ G
        + (168 * X ^ 2 + 96 * X ^ 3) * G =
      C 5 * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ G))
        + C (-75) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ G))
        + C 240 * (X ^ 4 * d⁄dX ℚ (d⁄dX ℚ G))
        + C 320 * (X ^ 5 * d⁄dX ℚ (d⁄dX ℚ G))
        + C (-12) * (X ^ 1 * d⁄dX ℚ G)
        + C 90 * (X ^ 2 * d⁄dX ℚ G)
        + C (-36) * (X ^ 3 * d⁄dX ℚ G)
        + C 672 * (X ^ 4 * d⁄dX ℚ G)
        + C 168 * (X ^ 2 * G)
        + C 96 * (X ^ 3 * G) := by
    simp only [map_neg, map_ofNat]
    ring
  rw [hexp] at h
  simp only [map_add, coeff_C_mul_eq] at h
  rw [coeff_X_pow_mul_d2 n 2 (by omega),
      coeff_X_pow_mul_d2 n 3 (by omega),
      coeff_X_pow_mul_d2 n 4 (by omega),
      coeff_X_pow_mul_d2 n 5 (by omega),
      coeff_X_pow_mul_d1 n 1 (by omega),
      coeff_X_pow_mul_d1 n 2 (by omega),
      coeff_X_pow_mul_d1 n 3 (by omega),
      coeff_X_pow_mul_d1 n 4 (by omega),
      coeff_X_pow_mul_d0 n 2 (by omega),
      coeff_X_pow_mul_d0 n 3 (by omega)] at h
  have h52 : n - 5 + 2 = n - 3 := by omega
  have h42 : n - 4 + 2 = n - 2 := by omega
  have h32 : n - 3 + 2 = n - 1 := by omega
  have h22 : n - 2 + 2 = n := by omega
  have h41 : n - 4 + 1 = n - 3 := by omega
  have h31 : n - 3 + 1 = n - 2 := by omega
  have h21 : n - 2 + 1 = n - 1 := by omega
  have h11 : n - 1 + 1 = n := by omega
  rw [h52, h42, h32, h22, h41, h31, h21, h11] at h
  simp only [← a_eq_coeff_G] at h
  have hc1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hc1, hc2, hc3, hc4, hc5] at h
  linear_combination h

end OMA.A118093Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a118093.main :=
  OMA.A118093Proof.main_proof
