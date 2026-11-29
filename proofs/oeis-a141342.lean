import OMAStatements.S_oeis_a141342
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Proof of OEIS A141342 linear recurrence

We prove the conjectured linear recurrence for OEIS A141342:
  (n - 1) * a(n) + (4*n - 16) * a(n - 1) + (-29*n + 65) * a(n - 2)
    + (-24*n + 84) * a(n - 3) + (-4*n + 16) * a(n - 4) = 0
for all n >= 4.

Let R = 1 + 8*X + 4*X^2, D = 1 - 4*X - X^2, S = (1 + X)^(1/2) evaluated at R - 1,
and G = (1 - 2*X - 2*X^2 - X*S) * D^(-1) be the generating series of a(n).
We establish S * S = R, differentiate to obtain R * S' = (4 + 4*X) * S,
and deduce the first-order linear ODE
  (X + 4*X^2 - 29*X^3 - 24*X^4 - 4*X^5) * G'
    + (-1 - 12*X + 7*X^2 + 12*X^3) * G = -1 - 12*X - 2*X^2.
Extracting the coefficient of X^n for n >= 4 yields the recurrence directly.
-/

namespace OMA.P_oeis_a141342

open PowerSeries
open OMA.S_oeis_a141342

private noncomputable def D : PowerSeries ℚ := 1 - 4 * X - X ^ 2

private noncomputable def G : PowerSeries ℚ :=
  (1 - 2 * X - 2 * X ^ 2 + (-X) * S) * D⁻¹

private lemma coeff_G (n : ℕ) : coeff n G = a n := rfl

private lemma S_sq : S * S = R := by
  have hsub : HasSubst (R - 1) := by
    apply HasSubst.of_constantCoeff_zero'
    simp [R]
  have hbin : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + X := by
    rw [← PowerSeries.binomialSeries_add]
    have h1 : (1 / 2 : ℚ) + (1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [h1, PowerSeries.binomialSeries_nat, pow_one]
  have h1 : (1 : PowerSeries ℚ).subst (R - 1) = 1 := by
    rw [show (1 : PowerSeries ℚ) = C 1 from (map_one C).symm, subst_C]
    exact map_one _
  unfold S
  rw [← subst_mul hsub, hbin, subst_add hsub, h1, subst_X hsub]
  ring

private lemma deriv_X : PowerSeries.derivative ℚ (X : PowerSeries ℚ) = 1 := by
  ext n
  rw [coeff_derivative, coeff_X, coeff_one]
  cases n <;> simp

private lemma deriv_X_sq : PowerSeries.derivative ℚ ((X : PowerSeries ℚ) ^ 2) = 2 * X := by
  rw [derivative_pow, deriv_X]
  simp [pow_one]

private lemma deriv_C (r : ℚ) : PowerSeries.derivative ℚ (C r) = 0 := by
  change PowerSeries.derivative ℚ (algebraMap ℚ (PowerSeries ℚ) r) = 0
  exact Derivation.map_algebraMap _ _

private lemma deriv_ofNat (k : ℕ) [k.AtLeastTwo] :
    PowerSeries.derivative ℚ (OfNat.ofNat k : PowerSeries ℚ) = 0 := by
  rw [show (OfNat.ofNat k : PowerSeries ℚ) = C (OfNat.ofNat k) from (map_ofNat C k).symm]
  exact deriv_C _

private lemma deriv_R : PowerSeries.derivative ℚ R = 8 + 8 * X := by
  unfold R
  rw [map_add, map_add, derivative_one, Derivation.leibniz, Derivation.leibniz,
    deriv_ofNat 8, deriv_ofNat 4, deriv_X, deriv_X_sq]
  ring

private lemma R_mul_deriv_S : R * PowerSeries.derivative ℚ S = (4 + 4 * X) * S := by
  have hd := congr_arg (PowerSeries.derivative ℚ) S_sq
  rw [Derivation.leibniz, deriv_R] at hd
  have h2 : (2 : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
    rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm, ← map_mul]
    norm_num
  have hmul : (2 : PowerSeries ℚ) * (R * PowerSeries.derivative ℚ S - (4 + 4 * X) * S) = 0 := by
    linear_combination S * hd - 2 * PowerSeries.derivative ℚ S * S_sq
  have hmul' : C (1 / 2 : ℚ) * ((2 : PowerSeries ℚ) *
      (R * PowerSeries.derivative ℚ S - (4 + 4 * X) * S)) = 0 := by
    rw [hmul, mul_zero]
  linear_combination hmul' - (R * PowerSeries.derivative ℚ S - (4 + 4 * X) * S) * h2

private lemma D_mul_G : D * G = 1 - 2 * X - 2 * X ^ 2 + (-X) * S := by
  have hD0 : constantCoeff D ≠ 0 := by simp [D]
  have hGD : G * D = 1 - 2 * X - 2 * X ^ 2 + (-X) * S :=
    (PowerSeries.eq_mul_inv_iff_mul_eq hD0).mp rfl
  linear_combination hGD

private lemma deriv_D_mul_G :
    D * PowerSeries.derivative ℚ G + (-4 - 2 * X) * G =
      (-2 - 4 * X) - S - X * PowerSeries.derivative ℚ S := by
  have hd := congr_arg (PowerSeries.derivative ℚ) D_mul_G
  have hD' : PowerSeries.derivative ℚ D = -4 - 2 * X := by
    unfold D
    rw [map_sub, map_sub, derivative_one, Derivation.leibniz, deriv_ofNat 4, deriv_X, deriv_X_sq]
    ring
  have hA' : PowerSeries.derivative ℚ (1 - 2 * X - 2 * X ^ 2 : PowerSeries ℚ) = -2 - 4 * X := by
    rw [map_sub, map_sub, derivative_one, Derivation.leibniz, Derivation.leibniz,
      deriv_ofNat 2, deriv_X, deriv_X_sq]
    ring
  rw [Derivation.leibniz, hD', map_add, hA', Derivation.leibniz, map_neg, deriv_X] at hd
  linear_combination hd

private lemma ode :
    (X + 4 * X ^ 2 - 29 * X ^ 3 - 24 * X ^ 4 - 4 * X ^ 5) * PowerSeries.derivative ℚ G +
      (-1 - 12 * X + 7 * X ^ 2 + 12 * X ^ 3) * G =
      -1 - 12 * X - 2 * X ^ 2 := by
  have h1 := deriv_D_mul_G
  have h2 := D_mul_G
  have h3 := R_mul_deriv_S
  unfold D at h1 h2
  unfold R at h3
  linear_combination
    (X + 8 * X ^ 2 + 4 * X ^ 3) * h1
      + (-1 - 12 * X - 8 * X ^ 2) * h2
      - X ^ 2 * h3

private lemma coeff_X_pow_mul (f : PowerSeries ℚ) :
    ∀ k n : ℕ, k ≤ n → coeff n (X ^ k * f) = coeff (n - k) f
  | 0, n, _ => by simp
  | k + 1, n, hk => by
    cases n with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := by omega
      rw [pow_succ', mul_assoc, coeff_succ_X_mul, coeff_X_pow_mul f k m hkm, Nat.succ_sub_succ]

private lemma coeff_X_pow_mul_of_lt (f : PowerSeries ℚ) :
    ∀ k n : ℕ, n < k → coeff n (X ^ k * f) = 0
  | 0, _, h => by omega
  | k + 1, n, h => by
    cases n with
    | zero =>
      rw [pow_succ', mul_assoc, coeff_zero_X_mul]
    | succ m =>
      rw [pow_succ', mul_assoc, coeff_succ_X_mul, coeff_X_pow_mul_of_lt f k m (by omega)]

private lemma coeff_X_pow_mul_deriv (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k - 1 ≤ n) :
    coeff n (X ^ k * PowerSeries.derivative ℚ G) =
      ((n : ℚ) - ((k - 1 : ℕ) : ℚ)) * a (n - (k - 1)) := by
  by_cases h : k ≤ n
  · rw [coeff_X_pow_mul (PowerSeries.derivative ℚ G) k n h, coeff_derivative, coeff_G]
    have hidx : n - k + 1 = n - (k - 1) := by omega
    rw [hidx]
    have hcast : ((n - k : ℕ) : ℚ) + 1 = (n : ℚ) - ((k - 1 : ℕ) : ℚ) := by
      have : (n - k : ℕ) + (k - 1 : ℕ) + 1 = n := by omega
      have hq : (((n - k : ℕ) + (k - 1 : ℕ) + 1 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast this
      push_cast at hq
      linarith
    rw [hcast, mul_comm]
  · have hlt : n < k := by omega
    have heq : n = k - 1 := by omega
    rw [coeff_X_pow_mul_of_lt _ k n hlt, heq]
    ring

private lemma coeff_X_pow_mul_G (k n : ℕ) (hkn : k ≤ n) :
    coeff n (X ^ k * G) = a (n - k) := by
  rw [coeff_X_pow_mul G k n hkn, coeff_G]

private lemma ofNat_smul_eq (k : ℕ) [k.AtLeastTwo] (f : PowerSeries ℚ) :
    (OfNat.ofNat k : ℚ) • f = (OfNat.ofNat k : PowerSeries ℚ) * f := by
  rw [Algebra.smul_def]
  change C (OfNat.ofNat k : ℚ) * f = (OfNat.ofNat k : PowerSeries ℚ) * f
  rw [map_ofNat]

private lemma coeff_rhs_eq_zero (n : ℕ) (hn : 4 ≤ n) :
    coeff n (-1 - 12 * X - 2 * X ^ 2 : PowerSeries ℚ) = 0 := by
  rw [map_sub, map_sub, map_neg, coeff_one]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have cX : coeff n (X : PowerSeries ℚ) = 0 := by rw [coeff_X]; simp [h1]
  have cX2 : coeff n ((X : PowerSeries ℚ) ^ 2) = 0 := by rw [coeff_X_pow]; simp [h2]
  rw [← ofNat_smul_eq 12, ← ofNat_smul_eq 2, map_smul, map_smul, cX, cX2]
  simp [h0]

theorem main_proof : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) - 1) * a n + (4 * (n : ℚ) - 16) * a (n - 1) + (-29 * (n : ℚ) + 65) * a (n - 2)
      + (-24 * (n : ℚ) + 84) * a (n - 3) + (-4 * (n : ℚ) + 16) * a (n - 4) = 0 := by
  intro n hn
  have hode := congr_arg (coeff n) ode
  rw [coeff_rhs_eq_zero n hn] at hode
  have hdecomp :
      (X + 4 * X ^ 2 - 29 * X ^ 3 - 24 * X ^ 4 - 4 * X ^ 5) * PowerSeries.derivative ℚ G +
        (-1 - 12 * X + 7 * X ^ 2 + 12 * X ^ 3) * G =
      X * PowerSeries.derivative ℚ G
        + (4 : ℚ) • (X ^ 2 * PowerSeries.derivative ℚ G)
        - (29 : ℚ) • (X ^ 3 * PowerSeries.derivative ℚ G)
        - (24 : ℚ) • (X ^ 4 * PowerSeries.derivative ℚ G)
        - (4 : ℚ) • (X ^ 5 * PowerSeries.derivative ℚ G)
        - G
        - (12 : ℚ) • (X * G)
        + (7 : ℚ) • (X ^ 2 * G)
        + (12 : ℚ) • (X ^ 3 * G) := by
    rw [ofNat_smul_eq 4, ofNat_smul_eq 29, ofNat_smul_eq 24, ofNat_smul_eq 4,
      ofNat_smul_eq 12, ofNat_smul_eq 7, ofNat_smul_eq 12]
    ring
  rw [hdecomp] at hode
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hode
  have hd1 := coeff_X_pow_mul_deriv 1 n (by omega) (by omega)
  have hd2 := coeff_X_pow_mul_deriv 2 n (by omega) (by omega)
  have hd3 := coeff_X_pow_mul_deriv 3 n (by omega) (by omega)
  have hd4 := coeff_X_pow_mul_deriv 4 n (by omega) (by omega)
  have hd5 := coeff_X_pow_mul_deriv 5 n (by omega) (by omega)
  have hg1 := coeff_X_pow_mul_G 1 n (by omega)
  have hg2 := coeff_X_pow_mul_G 2 n (by omega)
  have hg3 := coeff_X_pow_mul_G 3 n (by omega)
  have hg0 : coeff n G = a n := coeff_G n
  norm_num at hd1 hd2 hd3 hd4 hd5 hg1
  rw [hd1, hd2, hd3, hd4, hd5, hg0, hg1, hg2, hg3] at hode
  linarith

end OMA.P_oeis_a141342

theorem OMA.solution : type_of% @OMA.S_oeis_a141342.main :=
  OMA.P_oeis_a141342.main_proof
