import OMAStatements.S_oeis_a195204
import Mathlib

/-!
# Proof of OEIS A195204 (Peter Bala Stieltjes continued fraction)

We prove that the ordinary generating function of the polynomials `P_n(x)` defined by
`P_0(x) = 1` and `P_(n+1)(x) = x * (P_n(x) + P_n(x + 1))` matches the Stieltjes continued
fraction with partial numerators `a_(2k+1) = 2(x + k)` and `a_(2k) = k`.

The proof proceeds in three algebraic steps in `PowerSeries ℚ`:
1. Define the tridiagonal sequence `M n k x` with subdiagonal `k`, diagonal `2x + 3k`,
   and superdiagonal `2(x + k)`. Prove the shift identity
   `M n k (x + 1) = M n k x + 2 * M n (k + 1) x` by induction on `n`, which immediately
   yields `M n 0 x = P n x`.
2. Form the shifted power series `H x k = sum_n M (n + k) k x * X^n` and their ratios
   `J x k = H x k / (k * H x (k - 1))` (with `J x 0 = H x 0`), and verify the exact
   J-fraction recurrence
   `J x k = (1 - (2x + 3k) X - 2(x + k)(k + 1) X^2 * J x (k + 1))⁻¹`.
3. Contract the S-fraction `cf x (2 * m) (2 * k + 1)` via
   `T x m k = ((cf x (2 * m) (2 * k + 1))⁻¹ - k * X)⁻¹`, show that `T` satisfies the
   identical J-fraction recurrence, and deduce coefficient agreement up to degree `n`
   between `cf x (n + 1) 1`, `T x (n + 1) 0`, and `J x 0 = H x 0`.
-/

namespace OMA.A195204Proof

open OMA.S_oeis_a195204 PowerSeries

/-- Tridiagonal recurrence array whose `k = 0` column equals `P n x`. -/
def M : ℕ → ℕ → ℚ → ℚ
  | 0, k, _ => if k = 0 then 1 else 0
  | n + 1, 0, x => 2 * x * M n 0 x + 2 * x * M n 1 x
  | n + 1, k + 1, x =>
      ((k + 1 : ℕ) : ℚ) * M n k x +
      (2 * x + 3 * ((k + 1 : ℕ) : ℚ)) * M n (k + 1) x +
      2 * (x + ((k + 1 : ℕ) : ℚ)) * M n (k + 2) x

lemma M_shift (n k : ℕ) (x : ℚ) : M n k (x + 1) = M n k x + 2 * M n (k + 1) x := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [M]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [M, ih 0, ih 1]
      push_cast
      ring
    | succ k =>
      simp only [M, ih k, ih (k + 1), ih (k + 2)]
      push_cast
      ring

lemma M_zero_eq_P (n : ℕ) (x : ℚ) : M n 0 x = P n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [M, P, ← ih]
    rw [M_shift n 0 x]
    ring

lemma M_eq_zero_of_lt (n k : ℕ) (x : ℚ) (h : n < k) : M n k x = 0 := by
  induction n generalizing k with
  | zero =>
    have hk : k ≠ 0 := by omega
    simp [M, hk]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h0 : n < k := by omega
      have h1 : n < k + 1 := by omega
      have h2 : n < k + 2 := by omega
      simp [M, ih k h0, ih (k + 1) h1, ih (k + 2) h2]

lemma M_diag (k : ℕ) (x : ℚ) : M k k x = (k.factorial : ℚ) := by
  induction k with
  | zero => simp [M]
  | succ k ih =>
    have h1 : M k (k + 1) x = 0 := M_eq_zero_of_lt k (k + 1) x (by omega)
    have h2 : M k (k + 2) x = 0 := M_eq_zero_of_lt k (k + 2) x (by omega)
    simp only [M, ih, h1, h2, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Shifted generating function `H x k = sum_n M (n + k) k x * X^n`. -/
noncomputable def H (x : ℚ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => M (n + k) k x

lemma constantCoeff_H (x : ℚ) (k : ℕ) : constantCoeff (H x k) = (k.factorial : ℚ) := by
  simp [H, M_diag]

lemma isUnit_H (x : ℚ) (k : ℕ) : IsUnit (H x k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_H]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

lemma mul_inv_of_constantCoeff_ne_zero {f : PowerSeries ℚ} (hf : constantCoeff f ≠ 0) :
    f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f hf

lemma inv_mul_of_constantCoeff_ne_zero {f : PowerSeries ℚ} (hf : constantCoeff f ≠ 0) :
    f⁻¹ * f = 1 :=
  PowerSeries.inv_mul_cancel f hf

lemma eq_inv_of_mul_eq_one {f g : PowerSeries ℚ} (h : f * g = 1) : g = f⁻¹ := by
  have hf : constantCoeff f ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h
    simp [h0] at this
  calc
    g = 1 * g := (one_mul g).symm
    _ = (f⁻¹ * f) * g := by rw [inv_mul_of_constantCoeff_ne_zero hf]
    _ = f⁻¹ * (f * g) := mul_assoc _ _ _
    _ = f⁻¹ := by rw [h, mul_one]

lemma coeff_C_mul_X_mul (c : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    coeff (n + 1) (C c * X * f) = c * coeff n f := by
  rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]

lemma coeff_C_mul_X_sq_mul (c : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    coeff (n + 2) (C c * X ^ 2 * f) = c * coeff n f := by
  rw [mul_assoc, coeff_C_mul, pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul]

lemma H_zero_rec (x : ℚ) :
    (1 - C (2 * x) * X) * H x 0 - C (2 * x) * X ^ 2 * H x 1 = 1 := by
  ext n
  match n with
  | 0 =>
    simp [sub_mul, H, M]
  | 1 =>
    simp only [sub_mul, one_mul, map_sub, coeff_one]
    have hX2 : coeff 1 (C (2 * x) * X ^ 2 * H x 1) = 0 := by
      rw [mul_assoc, coeff_C_mul, pow_two, mul_assoc X X, coeff_succ_X_mul, coeff_zero_X_mul,
        mul_zero]
    rw [hX2, coeff_C_mul_X_mul]
    simp [H, M]
  | n + 2 =>
    simp only [sub_mul, one_mul, map_sub, coeff_one]
    rw [coeff_C_mul_X_mul, coeff_C_mul_X_sq_mul]
    simp only [H, coeff_mk, add_zero, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte]
    have hM : M (n + 2) 0 x = 2 * x * M (n + 1) 0 x + 2 * x * M (n + 1) 1 x := rfl
    linarith

lemma H_succ_rec (x : ℚ) (k : ℕ) :
    (1 - C (2 * x + 3 * ((k + 1 : ℕ) : ℚ)) * X) * H x (k + 1) -
      C (2 * (x + ((k + 1 : ℕ) : ℚ))) * X ^ 2 * H x (k + 2) =
    C ((k + 1 : ℕ) : ℚ) * H x k := by
  ext n
  match n with
  | 0 =>
    simp only [sub_mul, one_mul, map_sub, coeff_zero_eq_constantCoeff, map_mul, map_pow,
      constantCoeff_C, constantCoeff_X, mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero,
      constantCoeff_H, Nat.factorial_succ, Nat.cast_mul]
  | 1 =>
    simp only [sub_mul, one_mul, map_sub, coeff_C_mul]
    have hX2 : coeff 1 (C (2 * (x + ((k + 1 : ℕ) : ℚ))) * X ^ 2 * H x (k + 2)) = 0 := by
      rw [mul_assoc, coeff_C_mul, pow_two, mul_assoc X X, coeff_succ_X_mul, coeff_zero_X_mul,
        mul_zero]
    rw [hX2, coeff_C_mul_X_mul]
    simp only [H, coeff_mk, sub_zero]
    have hM : M (1 + (k + 1)) (k + 1) x =
        ((k + 1 : ℕ) : ℚ) * M (k + 1) k x +
        (2 * x + 3 * ((k + 1 : ℕ) : ℚ)) * M (k + 1) (k + 1) x +
        2 * (x + ((k + 1 : ℕ) : ℚ)) * M (k + 1) (k + 2) x := by
      rw [show 1 + (k + 1) = (k + 1) + 1 by omega]
      rfl
    have hzero : M (k + 1) (k + 2) x = 0 := M_eq_zero_of_lt (k + 1) (k + 2) x (by omega)
    rw [show 0 + (k + 1) = k + 1 by omega, show 1 + k = k + 1 by omega]
    rw [hM, hzero]
    ring
  | n + 2 =>
    simp only [sub_mul, one_mul, map_sub, coeff_C_mul]
    rw [coeff_C_mul_X_mul, coeff_C_mul_X_sq_mul]
    simp only [H, coeff_mk]
    have hM : M (n + 2 + (k + 1)) (k + 1) x =
        ((k + 1 : ℕ) : ℚ) * M (n + 2 + k) k x +
        (2 * x + 3 * ((k + 1 : ℕ) : ℚ)) * M (n + 1 + (k + 1)) (k + 1) x +
        2 * (x + ((k + 1 : ℕ) : ℚ)) * M (n + (k + 2)) (k + 2) x := by
      have h1 : n + 2 + (k + 1) = (n + 2 + k) + 1 := by omega
      have h2 : n + 1 + (k + 1) = n + 2 + k := by omega
      have h3 : n + (k + 2) = n + 2 + k := by omega
      rw [h1, h2, h3]
      rfl
    rw [hM]
    ring

/-- J-fraction tail series `J x k = H x k / (k * H x (k - 1))` with `J x 0 = H x 0`. -/
noncomputable def J (x : ℚ) : ℕ → PowerSeries ℚ
  | 0 => H x 0
  | k + 1 => H x (k + 1) * (C ((k + 1 : ℕ) : ℚ) * H x k)⁻¹

lemma constantCoeff_C_mul_H_ne_zero (x : ℚ) (k : ℕ) :
    constantCoeff (C ((k + 1 : ℕ) : ℚ) * H x k) ≠ 0 := by
  simp only [map_mul, constantCoeff_C, constantCoeff_H]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

lemma constantCoeff_J (x : ℚ) (k : ℕ) : constantCoeff (J x k) = 1 := by
  cases k with
  | zero => simp [J, constantCoeff_H]
  | succ k =>
    have hne := constantCoeff_C_mul_H_ne_zero x k
    have hmul : constantCoeff (C ((k + 1 : ℕ) : ℚ) * H x k) *
        constantCoeff ((C ((k + 1 : ℕ) : ℚ) * H x k)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_of_constantCoeff_ne_zero hne, map_one]
    have hinv : constantCoeff ((C ((k + 1 : ℕ) : ℚ) * H x k)⁻¹) =
        (constantCoeff (C ((k + 1 : ℕ) : ℚ) * H x k))⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hmul
    simp only [J, map_mul, hinv, constantCoeff_C, constantCoeff_H, Nat.factorial_succ,
      Nat.cast_mul]
    have hne' : (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    exact mul_inv_cancel₀ hne'

lemma J_rec (x : ℚ) (k : ℕ) :
    J x k = (1 - C (2 * x + 3 * (k : ℚ)) * X -
      C (2 * (x + (k : ℚ)) * ((k + 1 : ℕ) : ℚ)) * X ^ 2 * J x (k + 1))⁻¹ := by
  apply eq_inv_of_mul_eq_one
  cases k with
  | zero =>
    simp only [J, zero_add, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, map_one,
      one_mul]
    have hH0 : constantCoeff (H x 0) ≠ 0 := by simp [constantCoeff_H]
    calc
      (1 - C (2 * x) * X - C (2 * x) * X ^ 2 * (H x 1 * (H x 0)⁻¹)) * H x 0
          = (1 - C (2 * x) * X) * H x 0 - C (2 * x) * X ^ 2 * H x 1 * ((H x 0)⁻¹ * H x 0) := by
              ring
      _ = (1 - C (2 * x) * X) * H x 0 - C (2 * x) * X ^ 2 * H x 1 := by
              rw [inv_mul_of_constantCoeff_ne_zero hH0, mul_one]
      _ = 1 := H_zero_rec x
  | succ k =>
    simp only [J]
    have hne1 := constantCoeff_C_mul_H_ne_zero x k
    have hne2 := constantCoeff_C_mul_H_ne_zero x (k + 1)
    have hC2 : C (2 * (x + ((k + 1 : ℕ) : ℚ)) * ((k + 2 : ℕ) : ℚ)) =
        C (2 * (x + ((k + 1 : ℕ) : ℚ))) * C ((k + 2 : ℕ) : ℚ) := map_mul _ _ _
    rw [hC2]
    calc
      (1 - C (2 * x + 3 * ((k + 1 : ℕ) : ℚ)) * X -
          C (2 * (x + ((k + 1 : ℕ) : ℚ))) * C ((k + 2 : ℕ) : ℚ) * X ^ 2 *
            (H x (k + 2) * (C ((k + 2 : ℕ) : ℚ) * H x (k + 1))⁻¹)) *
          (H x (k + 1) * (C ((k + 1 : ℕ) : ℚ) * H x k)⁻¹)
          = ((1 - C (2 * x + 3 * ((k + 1 : ℕ) : ℚ)) * X) * H x (k + 1) -
              C (2 * (x + ((k + 1 : ℕ) : ℚ))) * X ^ 2 * H x (k + 2) *
                ((C ((k + 2 : ℕ) : ℚ) * H x (k + 1)) *
                  (C ((k + 2 : ℕ) : ℚ) * H x (k + 1))⁻¹)) *
              (C ((k + 1 : ℕ) : ℚ) * H x k)⁻¹ := by
              ring
      _ = ((1 - C (2 * x + 3 * ((k + 1 : ℕ) : ℚ)) * X) * H x (k + 1) -
              C (2 * (x + ((k + 1 : ℕ) : ℚ))) * X ^ 2 * H x (k + 2)) *
              (C ((k + 1 : ℕ) : ℚ) * H x k)⁻¹ := by
              rw [mul_inv_of_constantCoeff_ne_zero hne2, mul_one]
      _ = (C ((k + 1 : ℕ) : ℚ) * H x k) * (C ((k + 1 : ℕ) : ℚ) * H x k)⁻¹ := by
              rw [H_succ_rec x k]
      _ = 1 := mul_inv_of_constantCoeff_ne_zero hne1

lemma a_odd (x : ℚ) (k : ℕ) : a x (2 * k + 1) = 2 * (x + (k : ℚ)) := by
  simp [a]

lemma a_even (x : ℚ) (k : ℕ) : a x (2 * k + 2) = ((k + 1 : ℕ) : ℚ) := by
  have h2 : (2 * k + 2) / 2 = k + 1 := by omega
  simp [a, h2]

lemma constantCoeff_inv_eq_one {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    constantCoeff f⁻¹ = 1 := by
  have hne : constantCoeff f ≠ 0 := by rw [hf]; exact one_ne_zero
  have hmul : constantCoeff f * constantCoeff f⁻¹ = 1 := by
    rw [← map_mul, mul_inv_of_constantCoeff_ne_zero hne, map_one]
  rw [hf, one_mul] at hmul
  exact hmul

lemma constantCoeff_cf (x : ℚ) (m k : ℕ) : constantCoeff (cf x m k) = 1 := by
  induction m generalizing k with
  | zero => simp [cf]
  | succ m _ =>
    simp only [cf]
    apply constantCoeff_inv_eq_one
    simp

/-- Even contraction of the S-fraction `cf x (2 * m) (2 * k + 1)`. -/
noncomputable def T (x : ℚ) (m k : ℕ) : PowerSeries ℚ :=
  ((cf x (2 * m) (2 * k + 1))⁻¹ - C (k : ℚ) * X)⁻¹

lemma constantCoeff_T (x : ℚ) (m k : ℕ) : constantCoeff (T x m k) = 1 := by
  simp only [T]
  apply constantCoeff_inv_eq_one
  simp [constantCoeff_inv_eq_one (constantCoeff_cf x (2 * m) (2 * k + 1))]

lemma T_zero_col (x : ℚ) (m : ℕ) : T x m 0 = cf x (2 * m) 1 := by
  simp only [T, Nat.cast_zero, map_zero, zero_mul, sub_zero, mul_zero, zero_add]
  have hcf : constantCoeff (cf x (2 * m) 1) = 1 := constantCoeff_cf x (2 * m) 1
  have hne : constantCoeff (cf x (2 * m) 1) ≠ 0 := by rw [hcf]; exact one_ne_zero
  symm
  exact eq_inv_of_mul_eq_one (inv_mul_of_constantCoeff_ne_zero hne)

lemma inv_one_sub_mul_eq (S c : PowerSeries ℚ)
    (hS : constantCoeff S = 1) (hc : constantCoeff c = 0) :
    (1 - c * S)⁻¹ = 1 + c * (S⁻¹ - c)⁻¹ := by
  have hSne : constantCoeff S ≠ 0 := by rw [hS]; exact one_ne_zero
  have hSc : constantCoeff (S⁻¹ - c) ≠ 0 := by
    simp [constantCoeff_inv_eq_one hS, hc]
  symm
  apply eq_inv_of_mul_eq_one
  have hfac : 1 - c * S = S * (S⁻¹ - c) := by
    rw [mul_sub, mul_inv_of_constantCoeff_ne_zero hSne, mul_comm c S]
  calc
    (1 - c * S) * (1 + c * (S⁻¹ - c)⁻¹)
        = (1 - c * S) + c * ((1 - c * S) * (S⁻¹ - c)⁻¹) := by ring
    _ = (1 - c * S) + c * (S * ((S⁻¹ - c) * (S⁻¹ - c)⁻¹)) := by rw [hfac, mul_assoc]
    _ = (1 - c * S) + c * S := by rw [mul_inv_of_constantCoeff_ne_zero hSc, mul_one]
    _ = 1 := by ring

lemma T_rec (x : ℚ) (m k : ℕ) :
    T x (m + 1) k = (1 - C (2 * x + 3 * (k : ℚ)) * X -
      C (2 * (x + (k : ℚ)) * ((k + 1 : ℕ) : ℚ)) * X ^ 2 * T x m (k + 1))⁻¹ := by
  simp only [T]
  congr 1
  have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h2m]
  have hcf_step : (cf x ((2 * m + 1) + 1) (2 * k + 1))⁻¹ =
      1 - C (a x (2 * k + 1)) * X * cf x (2 * m + 1) (2 * k + 2) := by
    simp only [cf]
    have h1 : constantCoeff (1 - C (a x (2 * k + 1)) * X * cf x (2 * m + 1) (2 * k + 2)) = 1 := by
      simp
    have hne : constantCoeff (1 - C (a x (2 * k + 1)) * X * cf x (2 * m + 1) (2 * k + 2)) ≠ 0 := by
      rw [h1]; exact one_ne_zero
    symm
    exact eq_inv_of_mul_eq_one (inv_mul_of_constantCoeff_ne_zero hne)
  rw [hcf_step, a_odd]
  have hcf_even : cf x (2 * m + 1) (2 * k + 2) =
      1 + C ((k + 1 : ℕ) : ℚ) * X *
        ((cf x (2 * m) (2 * (k + 1) + 1))⁻¹ - C ((k + 1 : ℕ) : ℚ) * X)⁻¹ := by
    simp only [cf, a_even]
    have hidx : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by omega
    rw [hidx]
    exact inv_one_sub_mul_eq (cf x (2 * m) (2 * (k + 1) + 1)) (C ((k + 1 : ℕ) : ℚ) * X)
      (constantCoeff_cf x (2 * m) (2 * (k + 1) + 1)) (by simp)
  rw [hcf_even]
  have hC1 : C (2 * x + 3 * (k : ℚ)) = C (2 * (x + (k : ℚ))) + C (k : ℚ) := by
    rw [← map_add]; congr 1; ring
  have hC2 : C (2 * (x + (k : ℚ)) * ((k + 1 : ℕ) : ℚ)) =
      C (2 * (x + (k : ℚ))) * C ((k + 1 : ℕ) : ℚ) := map_mul _ _ _
  rw [hC1, hC2]
  ring

/-- Two power series agree on all coefficients of degree strictly less than `d`. -/
def Agree (d : ℕ) (f g : PowerSeries ℚ) : Prop :=
  ∀ i < d, coeff i f = coeff i g

lemma Agree.one_of_constantCoeff {f g : PowerSeries ℚ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) : Agree 1 f g := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp [coeff_zero_eq_constantCoeff, hf, hg]

lemma Agree.X_mul {d : ℕ} {f g : PowerSeries ℚ} (h : Agree d f g) :
    Agree (d + 1) (X * f) (X * g) := by
  intro i hi
  cases i with
  | zero => simp
  | succ i =>
    simp only [coeff_succ_X_mul]
    exact h i (by omega)

lemma Agree.X_sq_mul {d : ℕ} {f g : PowerSeries ℚ} (h : Agree d f g) :
    Agree (d + 2) (X ^ 2 * f) (X ^ 2 * g) := by
  rw [pow_two, mul_assoc, mul_assoc]
  exact h.X_mul.X_mul

lemma Agree.C_mul {d : ℕ} {f g : PowerSeries ℚ} (c : ℚ) (h : Agree d f g) :
    Agree d (C c * f) (C c * g) := by
  intro i hi
  simp only [coeff_C_mul, h i hi]

lemma Agree.sub_left {d : ℕ} {f g : PowerSeries ℚ} (a : PowerSeries ℚ) (h : Agree d f g) :
    Agree d (a - f) (a - g) := by
  intro i hi
  simp only [map_sub, h i hi]

lemma Agree.inv {d : ℕ} {f g : PowerSeries ℚ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (h : Agree d f g) :
    Agree d f⁻¹ g⁻¹ := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      simp [coeff_zero_eq_constantCoeff, constantCoeff_inv_eq_one hf, constantCoeff_inv_eq_one hg]
    | succ i =>
      have hfne : constantCoeff f ≠ 0 := by rw [hf]; exact one_ne_zero
      have hgne : constantCoeff g ≠ 0 := by rw [hg]; exact one_ne_zero
      have hfmul : coeff (i + 1) (f * f⁻¹) = 0 := by
        rw [mul_inv_of_constantCoeff_ne_zero hfne, coeff_one]
        simp
      have hgmul : coeff (i + 1) (g * g⁻¹) = 0 := by
        rw [mul_inv_of_constantCoeff_ne_zero hgne, coeff_one]
        simp
      have hsplit : ∀ (p q : PowerSeries ℚ), constantCoeff p = 1 →
          coeff (i + 1) (p * q) =
            coeff (i + 1) q +
            ∑ j ∈ Finset.range (i + 1), coeff (j + 1) p * coeff (i - j) q := by
        intro p q hp
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a p * coeff b q),
          Finset.sum_range_succ']
        simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff, hp, one_mul, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have : i + 1 - (j + 1) = i - j := by omega
        rw [this]
      rw [hsplit f f⁻¹ hf] at hfmul
      rw [hsplit g g⁻¹ hg] at hgmul
      have hsum : ∑ j ∈ Finset.range (i + 1), coeff (j + 1) f * coeff (i - j) f⁻¹ =
          ∑ j ∈ Finset.range (i + 1), coeff (j + 1) g * coeff (i - j) g⁻¹ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [h (j + 1) (by omega), ih (i - j) (by omega) (by omega)]
      linarith

lemma T_agree_J (x : ℚ) (m k : ℕ) : Agree (2 * m + 1) (T x m k) (J x k) := by
  induction m generalizing k with
  | zero =>
    exact Agree.one_of_constantCoeff (constantCoeff_T x 0 k) (constantCoeff_J x k)
  | succ m ih =>
    rw [T_rec, J_rec]
    have hstep : Agree (2 * m + 3)
        (1 - C (2 * x + 3 * (k : ℚ)) * X -
          C (2 * (x + (k : ℚ)) * ((k + 1 : ℕ) : ℚ)) * X ^ 2 * T x m (k + 1))
        (1 - C (2 * x + 3 * (k : ℚ)) * X -
          C (2 * (x + (k : ℚ)) * ((k + 1 : ℕ) : ℚ)) * X ^ 2 * J x (k + 1)) := by
      have h1 := (ih (k + 1)).X_sq_mul.C_mul (2 * (x + (k : ℚ)) * ((k + 1 : ℕ) : ℚ))
      have h2 := h1.sub_left (1 - C (2 * x + 3 * (k : ℚ)) * X)
      simpa only [mul_assoc] using h2
    exact hstep.inv (by simp) (by simp)

lemma cf_agree (x : ℚ) (m m' k : ℕ) : Agree (min m m' + 1) (cf x m k) (cf x m' k) := by
  induction m generalizing m' k with
  | zero =>
    simpa using Agree.one_of_constantCoeff (constantCoeff_cf x 0 k) (constantCoeff_cf x m' k)
  | succ m ih =>
    cases m' with
    | zero =>
      simpa using Agree.one_of_constantCoeff (constantCoeff_cf x (m + 1) k)
        (constantCoeff_cf x 0 k)
    | succ m' =>
      simp only [cf, Nat.succ_min_succ]
      have h1 := (ih m' (k + 1)).X_mul.C_mul (a x k)
      have h2 := h1.sub_left 1
      have h3 : Agree (min m m' + 1 + 1)
          (1 - C (a x k) * X * cf x m (k + 1))
          (1 - C (a x k) * X * cf x m' (k + 1)) := by
        simpa only [mul_assoc] using h2
      exact h3.inv (by simp) (by simp)

theorem main_proof : ∀ (x : ℚ) (n : ℕ), PowerSeries.coeff n (cf x (n + 1) 1) = P n x := by
  intro x n
  have h1 : coeff n (cf x (n + 1) 1) = coeff n (cf x (2 * (n + 1)) 1) :=
    cf_agree x (n + 1) (2 * (n + 1)) 1 n (by omega)
  have h2 : coeff n (T x (n + 1) 0) = coeff n (J x 0) :=
    T_agree_J x (n + 1) 0 n (by omega)
  rw [h1, ← T_zero_col x (n + 1), h2]
  simp only [J, H, coeff_mk, add_zero]
  exact M_zero_eq_P n x

end OMA.A195204Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a195204.main :=
  OMA.A195204Proof.main_proof
