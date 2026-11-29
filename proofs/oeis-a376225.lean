import OMAStatements.S_oeis_a376225
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Proof of OEIS A376225

We prove Paul D. Hanna's conjectured closed form for `[x^(2n+1)] A(x)^(3n+1)` via algebraic
Lagrange inversion in `PowerSeries ℚ`.

1. Construct the square root `R` of `A` with `R(0) = 1`, `R'(0) = 1/2`, `R^2 = A`.
2. Let `U = X * (R^3)⁻¹`, let `Y` be its compositional inverse (`U(Y) = X`), and let
   `P = R(Y)`, so `Y = X * P^3` and `Y' = P^3 * W` where `W = 1 + 3 * X * P' * P⁻¹`.
3. Prove the Lagrange inversion identity `coeff m (G.subst Y * W) = coeff m (G * R^(3*m))`
   for all `G : PowerSeries ℚ` and `m ≥ 1`, using lower-triangular matrix inversion on the
   substitution coefficients `coeff r (U^j)`.
4. From `G = 1` at `m = 2n`, deduce `coeff (2n) (X * P' * P⁻¹) = -1`, which gives
   `P(X) * P(-X) = 1 - X^2` and hence `coeff (2n+1) P⁻¹ = -∑_{k=0}^n coeff (2k+1) P`.
5. Applying Lagrange inversion with `G = R` and `G = R⁻¹` at `m = 2n+1` yields the
   recurrence `S n = (3n+2) * S (n-1)` for `S n = ∑_{k=0}^n coeff (2k+1) P`, proving
   `coeff (2n+1) (A^(3n+1)) = (3n+1) * ∏_{k=1}^n (3k+2)`.
-/

namespace OMA.A376225Proof

open PowerSeries Finset BigOperators

/-! ### Helper lemmas for PowerSeries over ℚ -/

private lemma coeff_X_mul_derivative (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

private lemma mul_inv_cancel_of_const_eq_one {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero)

private lemma inv_mul_cancel_of_const_eq_one {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    f⁻¹ * f = 1 :=
  PowerSeries.inv_mul_cancel f (by rw [hf]; exact one_ne_zero)

private lemma constantCoeff_inv_of_const_eq_one {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    constantCoeff f⁻¹ = 1 := by
  simp [hf]

private lemma subst_one_eq {g : PowerSeries ℚ} (hg : HasSubst g) :
    (1 : PowerSeries ℚ).subst g = 1 := by
  rw [← coe_substAlgHom hg, map_one]

private lemma constantCoeff_subst_of_const_zero {f g : PowerSeries ℚ} (hg : HasSubst g)
    (hg0 : constantCoeff g = 0) :
    constantCoeff (f.subst g) = constantCoeff f := by
  have h := PowerSeries.constantCoeff_subst hg f
  simp only [smul_eq_mul, map_pow] at h
  change constantCoeff (f.subst g) = ∑ᶠ (d : ℕ), coeff d f * (constantCoeff g) ^ d at h
  rw [h, hg0, finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro d hd
    simp [zero_pow hd]

private lemma subst_inv_of_const_eq_one {f g : PowerSeries ℚ} (hg : HasSubst g)
    (hg0 : constantCoeff g = 0) (hf : constantCoeff f = 1) :
    f⁻¹.subst g = (f.subst g)⁻¹ := by
  have hfg : constantCoeff (f.subst g) = 1 := by
    rw [constantCoeff_subst_of_const_zero hg hg0, hf]
  have h1 : f⁻¹.subst g * f.subst g = 1 := by
    rw [← subst_mul hg, inv_mul_cancel_of_const_eq_one hf, subst_one_eq hg]
  calc
    f⁻¹.subst g = f⁻¹.subst g * (f.subst g * (f.subst g)⁻¹) := by
      rw [mul_inv_cancel_of_const_eq_one hfg, mul_one]
    _ = (f⁻¹.subst g * f.subst g) * (f.subst g)⁻¹ := by ring
    _ = (f.subst g)⁻¹ := by rw [h1, one_mul]

private lemma derivative_mul_eq (f g : PowerSeries ℚ) :
    derivative ℚ (f * g) = f * derivative ℚ g + g * derivative ℚ f := by
  rw [Derivation.leibniz (derivative ℚ) f g, smul_eq_mul, smul_eq_mul]

/-! ### Step 1: Square root of A -/

private noncomputable def sqrtCoeff (A : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (coeff (n + 1) A - ∑ k : Fin n, sqrtCoeff A (k.1 + 1) * sqrtCoeff A (n - k.1)) / 2

private lemma sqrtCoeff_zero (A : PowerSeries ℚ) : sqrtCoeff A 0 = 1 := by
  rw [sqrtCoeff]

private lemma sqrtCoeff_succ (A : PowerSeries ℚ) (n : ℕ) :
    sqrtCoeff A (n + 1) =
      (coeff (n + 1) A - ∑ k : Fin n, sqrtCoeff A (k.1 + 1) * sqrtCoeff A (n - k.1)) / 2 := by
  rw [sqrtCoeff]

private lemma exists_sqrt (A : PowerSeries ℚ) (hA0 : constantCoeff A = 1)
    (hA1 : coeff 1 A = 1) :
    ∃ R : PowerSeries ℚ, constantCoeff R = 1 ∧ coeff 1 R = 1 / 2 ∧ R ^ 2 = A := by
  let R : PowerSeries ℚ := PowerSeries.mk (sqrtCoeff A)
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff, coeff_mk, sqrtCoeff_zero]
  · rw [coeff_mk, sqrtCoeff_succ A 0]
    simp [hA1]
  · ext m
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i R * coeff j R)]
    cases m with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, R, coeff_mk,
        sqrtCoeff_zero, mul_one, coeff_zero_eq_constantCoeff, hA0]
    | succ n =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid :
          ∑ k ∈ Finset.range n, coeff (k + 1) R * coeff (n + 1 - (k + 1)) R =
            ∑ k : Fin n, sqrtCoeff A (k.1 + 1) * sqrtCoeff A (n - k.1) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [R, coeff_mk, Nat.add_sub_add_right]
      have h0 : coeff 0 R = 1 := by rw [coeff_mk, sqrtCoeff_zero]
      have hsucc : coeff (n + 1) R =
          (coeff (n + 1) A - ∑ k : Fin n, sqrtCoeff A (k.1 + 1) * sqrtCoeff A (n - k.1)) / 2 := by
        rw [coeff_mk, sqrtCoeff_succ]
      simp only [Nat.sub_self, Nat.sub_zero, h0, one_mul, mul_one]
      rw [hmid, hsucc]
      ring

/-! ### Step 2 & 3: Algebraic Lagrange Inversion for U = X * (R^3)⁻¹ -/

section LagrangeInversion

private noncomputable def U_series (R : PowerSeries ℚ) : PowerSeries ℚ := X * (R ^ 3)⁻¹

private lemma constantCoeff_U (R : PowerSeries ℚ) : constantCoeff (U_series R) = 0 := by
  simp [U_series]

private lemma coeff_U_pow_eq (R : PowerSeries ℚ) (r j : ℕ) :
    coeff r ((U_series R) ^ j) =
      if j ≤ r then coeff (r - j) (((R ^ 3)⁻¹) ^ j) else 0 := by
  have h : (U_series R) ^ j = X ^ j * ((R ^ 3)⁻¹) ^ j := by
    rw [U_series, mul_pow]
  rw [h, coeff_X_pow_mul']

variable (R : PowerSeries ℚ) (hR0 : constantCoeff R = 1)
include hR0

private lemma constantCoeff_R_cube : constantCoeff (R ^ 3) = 1 := by
  simp [hR0]

private lemma coeff_one_U : coeff 1 (U_series R) = 1 := by
  rw [U_series, coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
  exact constantCoeff_inv_of_const_eq_one (constantCoeff_R_cube R hR0)

private lemma isUnit_coeff_one_U : IsUnit (coeff 1 (U_series R)) := by
  rw [coeff_one_U R hR0]
  exact isUnit_one

private noncomputable def Y_series : PowerSeries ℚ :=
  (U_series R).substInvOfIsUnit (isUnit_coeff_one_U R hR0)

private lemma constantCoeff_Y : constantCoeff (Y_series R hR0) = 0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit _ _

private lemma hasSubst_Y : HasSubst (Y_series R hR0) :=
  PowerSeries.HasSubst.substInvOfIsUnit _ _

private lemma subst_U_Y : (U_series R).subst (Y_series R hR0) = X :=
  PowerSeries.subst_substInvOfIsUnit_right _ (constantCoeff_U R) _

private lemma coeff_one_Y : coeff 1 (Y_series R hR0) = 1 := by
  rw [Y_series, PowerSeries.coeff_one_substInvOfIsUnit]
  have h1 : (isUnit_coeff_one_U R hR0).unit = 1 := by
    ext
    exact coeff_one_U R hR0
  rw [h1, inv_one, Units.val_one]

private noncomputable def P_series : PowerSeries ℚ := R.subst (Y_series R hR0)

private lemma constantCoeff_P : constantCoeff (P_series R hR0) = 1 := by
  rw [P_series, constantCoeff_subst_of_const_zero (hasSubst_Y R hR0) (constantCoeff_Y R hR0), hR0]

private lemma Y_eq_X_mul_P_cube : Y_series R hR0 = X * (P_series R hR0) ^ 3 := by
  have hUR : U_series R * R ^ 3 = X := by
    rw [U_series, mul_assoc, inv_mul_cancel_of_const_eq_one (constantCoeff_R_cube R hR0), mul_one]
  have hsub := congr_arg (PowerSeries.subst (Y_series R hR0)) hUR
  rw [subst_mul (hasSubst_Y R hR0), subst_pow (hasSubst_Y R hR0),
    subst_X (hasSubst_Y R hR0), subst_U_Y R hR0] at hsub
  exact hsub.symm

private noncomputable def W_series : PowerSeries ℚ :=
  1 + 3 * X * derivative ℚ (P_series R hR0) * (P_series R hR0)⁻¹

private lemma derivative_Y_eq :
    derivative ℚ (Y_series R hR0) = (P_series R hR0) ^ 3 * W_series R hR0 := by
  have hP0 := constantCoeff_P R hR0
  have hPinv : P_series R hR0 * (P_series R hR0)⁻¹ = 1 := mul_inv_cancel_of_const_eq_one hP0
  rw [Y_eq_X_mul_P_cube R hR0, derivative_mul_eq, derivative_X, mul_one, derivative_pow, W_series]
  push_cast
  calc
    X * (3 * (P_series R hR0) ^ 2 * derivative ℚ (P_series R hR0)) + (P_series R hR0) ^ 3
      = (P_series R hR0) ^ 3 * 1 +
          (P_series R hR0) ^ 2 * (P_series R hR0 * (P_series R hR0)⁻¹) *
            (3 * X * derivative ℚ (P_series R hR0)) := by
          rw [hPinv]; ring
    _ = (P_series R hR0) ^ 3 * (1 + 3 * X * derivative ℚ (P_series R hR0) * (P_series R hR0)⁻¹) := by
          ring

private lemma X_mul_derivative_Y_pow (r : ℕ) (hr : 1 ≤ r) :
    X * derivative ℚ ((Y_series R hR0) ^ r) =
      (r : ℚ) • ((Y_series R hR0) ^ r * W_series R hR0) := by
  rw [derivative_pow, derivative_Y_eq R hR0]
  have hY : (Y_series R hR0) ^ (r - 1) * (X * (P_series R hR0) ^ 3) = (Y_series R hR0) ^ r := by
    rw [← Y_eq_X_mul_P_cube R hR0, ← pow_succ, Nat.sub_add_cancel hr]
  rw [Algebra.smul_def, map_natCast]
  calc
    X * ((r : PowerSeries ℚ) * (Y_series R hR0) ^ (r - 1) *
        ((P_series R hR0) ^ 3 * W_series R hR0))
      = (r : PowerSeries ℚ) * (((Y_series R hR0) ^ (r - 1) * (X * (P_series R hR0) ^ 3)) *
          W_series R hR0) := by ring
    _ = (r : PowerSeries ℚ) * ((Y_series R hR0) ^ r * W_series R hR0) := by
          rw [hY]

private lemma coeff_Y_pow_eq_zero_of_lt {m r : ℕ} (h : m < r) :
    coeff m ((Y_series R hR0) ^ r) = 0 := by
  rw [Y_eq_X_mul_P_cube R hR0, mul_pow, coeff_X_pow_mul']
  simp [Nat.not_le_of_lt h]

private lemma coeff_U_pow_diag (j : ℕ) : coeff j ((U_series R) ^ j) = 1 := by
  rw [coeff_U_pow_eq]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow]
  rw [constantCoeff_inv_of_const_eq_one (constantCoeff_R_cube R hR0), one_pow]

/-- Key algebraic cancellation: the matrix `L_{m, r} = (r/m) * coeff (m - r) (R^(3*m))`
is a left inverse of the substitution matrix `B_{r, j} = coeff r (U^j)`. -/
private lemma lagrange_matrix_cancel (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    ∑ r ∈ Finset.Icc j m,
      ((r : ℚ) / (m : ℚ)) * coeff (m - r) (R ^ (3 * m)) * coeff r ((U_series R) ^ j) =
      if m = j then 1 else 0 := by
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hj hjm))
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  -- Reindex r = j + k for k ∈ range (m - j + 1)
  let F : PowerSeries ℚ := (R ^ 3)⁻¹
  have hRF : R ^ 3 * F = 1 := mul_inv_cancel_of_const_eq_one (constantCoeff_R_cube R hR0)
  have hsum_eq :
      ∑ r ∈ Finset.Icc j m,
        ((r : ℚ) / (m : ℚ)) * coeff (m - r) (R ^ (3 * m)) * coeff r ((U_series R) ^ j) =
      (1 / (m : ℚ)) *
        ∑ k ∈ Finset.range (m - j + 1),
          ((j : ℚ) + (k : ℚ)) * coeff (m - j - k) (R ^ (3 * m)) * coeff k (F ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun r => r - j) (fun k => j + k) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      simp only [Finset.mem_range]
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      omega
    · intro k _
      omega
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      rw [coeff_U_pow_eq]
      simp only [hr.1, ↓reduceIte]
      have hrj : (r : ℚ) = (j : ℚ) + ((r - j : ℕ) : ℚ) := by
        have : j + (r - j) = r := by omega
        exact_mod_cast this.symm
      have hsub : m - r = m - j - (r - j) := by omega
      rw [hrj, hsub]
      ring
  rw [hsum_eq]
  set d := m - j with hd_def
  by_cases hmj : m = j
  · subst hmj
    have hF0 : constantCoeff F = 1 :=
      constantCoeff_inv_of_const_eq_one (constantCoeff_R_cube R hR0)
    simp only [hd_def, Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, add_zero, coeff_zero_eq_constantCoeff, map_pow, hR0, hF0, one_pow,
      mul_one, ↓reduceIte]
    field_simp [hm_ne]
  · simp only [hmj, ↓reduceIte]
    have hd_pos : 1 ≤ d := by omega
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    have hm_eq : m = d + j := by omega
    -- Split the sum into the j-part and the k-part
    have hsplit :
        ∑ k ∈ Finset.range (d + 1),
          ((j : ℚ) + (k : ℚ)) * coeff (d - k) (R ^ (3 * m)) * coeff k (F ^ j) =
        (j : ℚ) * (∑ k ∈ Finset.range (d + 1), coeff (d - k) (R ^ (3 * m)) * coeff k (F ^ j)) +
          ∑ k ∈ Finset.range (d + 1), coeff (d - k) (R ^ (3 * m)) * ((k : ℚ) * coeff k (F ^ j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    -- Evaluate Term 1
    have hT1 :
        ∑ k ∈ Finset.range (d + 1), coeff (d - k) (R ^ (3 * m)) * coeff k (F ^ j) =
          coeff d (R ^ (3 * d)) := by
      have hmul :
          coeff d (R ^ (3 * m) * F ^ j) =
            ∑ k ∈ Finset.range (d + 1), coeff (d - k) (R ^ (3 * m)) * coeff k (F ^ j) := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_nbij' (fun i => d - i) (fun k => d - k) ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro i hi; simp only [Finset.mem_range] at hi; omega
        · intro k hk; simp only [Finset.mem_range] at hk; omega
        · intro i hi
          simp only [Finset.mem_range] at hi
          have : d - (d - i) = i := by omega
          rw [this]
      rw [← hmul]
      have hpow : R ^ (3 * m) * F ^ j = R ^ (3 * d) := by
        have h1 : 3 * m = 3 * d + 3 * j := by omega
        rw [h1, pow_add, mul_assoc, show R ^ (3 * j) = (R ^ 3) ^ j by rw [← pow_mul],
          ← mul_pow, hRF, one_pow, mul_one]
      rw [hpow]
    -- Evaluate Term 2
    have hT2 :
        ∑ k ∈ Finset.range (d + 1), coeff (d - k) (R ^ (3 * m)) * ((k : ℚ) * coeff k (F ^ j)) =
          -(j : ℚ) * coeff d (R ^ (3 * d)) := by
      have hmul :
          coeff d (R ^ (3 * m) * (X * derivative ℚ (F ^ j))) =
            ∑ k ∈ Finset.range (d + 1),
              coeff (d - k) (R ^ (3 * m)) * ((k : ℚ) * coeff k (F ^ j)) := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_nbij' (fun i => d - i) (fun k => d - k) ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro i hi; simp only [Finset.mem_range] at hi; omega
        · intro k hk; simp only [Finset.mem_range] at hk; omega
        · intro i hi
          simp only [Finset.mem_range] at hi
          have : d - (d - i) = i := by omega
          rw [this, coeff_X_mul_derivative]
      rw [← hmul]
      -- Compute d • (R^(3*m) * (X * (F^j)')) = -(j : ℚ) • (X * ((R^3)^d)')
      have hderiv :
          (d : ℚ) • (R ^ (3 * m) * (X * derivative ℚ (F ^ j))) =
            (-(j : ℚ)) • (X * derivative ℚ ((R ^ 3) ^ d)) := by
        rw [derivative_pow F j, derivative_inv' (R ^ 3), derivative_pow (R ^ 3) d,
          Algebra.smul_def, Algebra.smul_def, map_natCast, map_neg, map_natCast]
        have hm1 : 3 * m = 3 * (d - 1) + 3 * (j + 1) := by omega
        have hcancel : R ^ (3 * m) * (F ^ (j - 1) * F ^ 2) = (R ^ 3) ^ (d - 1) := by
          have hj1 : F ^ (j - 1) * F ^ 2 = F ^ (j + 1) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hj1, hm1, pow_add, mul_assoc,
            show R ^ (3 * (j + 1)) = (R ^ 3) ^ (j + 1) by rw [← pow_mul],
            ← mul_pow, hRF, one_pow, mul_one, ← pow_mul]
        calc
          (d : PowerSeries ℚ) *
              (R ^ (3 * m) * (X * ((j : PowerSeries ℚ) * F ^ (j - 1) *
                (-F ^ 2 * derivative ℚ (R ^ 3)))))
            = -(j : PowerSeries ℚ) *
                (X * ((d : PowerSeries ℚ) * (R ^ (3 * m) * (F ^ (j - 1) * F ^ 2)) *
                  derivative ℚ (R ^ 3))) := by ring
          _ = -(j : PowerSeries ℚ) *
                (X * ((d : PowerSeries ℚ) * (R ^ 3) ^ (d - 1) * derivative ℚ (R ^ 3))) := by
              rw [hcancel]
      have hcoeff := congr_arg (coeff d) hderiv
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, coeff_X_mul_derivative, ← pow_mul] at hcoeff
      have hcoeff' : (d : ℚ) * coeff d (R ^ (3 * m) * (X * derivative ℚ (F ^ j))) =
          (d : ℚ) * (-(j : ℚ) * coeff d (R ^ (3 * d))) := by
        linear_combination hcoeff
      exact mul_left_cancel₀ hd_ne hcoeff'
    rw [hsplit, hT1, hT2]
    ring

/-- The substitution matrix relation: `∑_{r=j}^m coeff m (Y^r) * coeff r (U^j) = δ_{m, j}`. -/
private lemma subst_matrix_cancel (m j : ℕ) :
    ∑ r ∈ Finset.Icc j m, coeff m ((Y_series R hR0) ^ r) * coeff r ((U_series R) ^ j) =
      if m = j then 1 else 0 := by
  have h1 : coeff m (((U_series R) ^ j).subst (Y_series R hR0)) =
      if m = j then 1 else 0 := by
    rw [subst_pow (hasSubst_Y R hR0), subst_U_Y R hR0, coeff_X_pow]
  rw [← h1, coeff_subst' (hasSubst_Y R hR0)]
  simp_rw [smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc j m)]
  · refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  · intro r hr
    simp only [Function.mem_support, ne_eq] at hr
    simp only [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · by_contra hlt
      push Not at hlt
      rw [coeff_U_pow_eq] at hr
      simp [Nat.not_le_of_lt hlt] at hr
    · by_contra hgt
      push Not at hgt
      rw [coeff_Y_pow_eq_zero_of_lt R hR0 hgt] at hr
      simp at hr

/-- Classical Lagrange inversion for powers of `Y`:
`m * coeff m (Y^r) = r * coeff (m - r) (R^(3*m))` for `1 ≤ r ≤ m`. -/
private lemma lagrange_pow_Y (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    (m : ℚ) * coeff m ((Y_series R hR0) ^ r) = (r : ℚ) * coeff (m - r) (R ^ (3 * m)) := by
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  suffices h : coeff m ((Y_series R hR0) ^ r) =
      ((r : ℚ) / (m : ℚ)) * coeff (m - r) (R ^ (3 * m)) by
    rw [h]
    field_simp [hm_ne]
  -- Downward induction on r from m to 1 (i.e. strong induction on k = m - r)
  have key : ∀ k : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ m → m - j = k →
      coeff m ((Y_series R hR0) ^ j) = ((j : ℚ) / (m : ℚ)) * coeff (m - j) (R ^ (3 * m)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hj hjm hkj
      have hdiff :
          ∑ t ∈ Finset.Icc j m,
            (coeff m ((Y_series R hR0) ^ t) - ((t : ℚ) / (m : ℚ)) * coeff (m - t) (R ^ (3 * m))) *
              coeff t ((U_series R) ^ j) = 0 := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, subst_matrix_cancel R hR0 m j,
          lagrange_matrix_cancel R hR0 m j hj hjm, sub_self]
      rw [Finset.sum_eq_single j] at hdiff
      · rw [coeff_U_pow_diag R hR0 j, mul_one] at hdiff
        linarith
      · intro t ht htj
        simp only [Finset.mem_Icc] at ht
        have hlt : m - t < k := by omega
        have ht_eq := ih (m - t) hlt t (by omega) ht.2 rfl
        rw [ht_eq, sub_self, zero_mul]
      · intro hj_not
        exfalso
        exact hj_not (Finset.mem_Icc.mpr ⟨le_refl j, hjm⟩)
  exact key (m - r) r hr hrm rfl

/-- Coefficient of `Y^r * W` for `r ≥ 1`, `m ≥ 1`. -/
private lemma coeff_Y_pow_mul_W (m r : ℕ) (hr : 1 ≤ r) :
    coeff m ((Y_series R hR0) ^ r * W_series R hR0) =
      if r ≤ m then coeff (m - r) (R ^ (3 * m)) else 0 := by
  have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have h1 := congr_arg (coeff m) (X_mul_derivative_Y_pow R hR0 r hr)
  rw [coeff_X_mul_derivative, map_smul, smul_eq_mul] at h1
  by_cases hrm : r ≤ m
  · simp only [hrm, ↓reduceIte]
    rw [lagrange_pow_Y R hR0 m r hr hrm] at h1
    exact mul_left_cancel₀ hr_ne h1.symm
  · simp only [hrm, ↓reduceIte]
    have hlt : m < r := by omega
    rw [coeff_Y_pow_eq_zero_of_lt R hR0 hlt, mul_zero] at h1
    exact mul_left_cancel₀ hr_ne (by linarith)

/-- Lagrange inversion for any `G : PowerSeries ℚ` with `constantCoeff G = 0` and `m ≥ 1`. -/
private lemma lagrange_zero_const (G : PowerSeries ℚ) (hG0 : constantCoeff G = 0)
    (m : ℕ) :
    coeff m (G.subst (Y_series R hR0) * W_series R hR0) = coeff m (G * R ^ (3 * m)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : ∀ i ∈ Finset.range (m + 1),
      coeff i (G.subst (Y_series R hR0)) =
        ∑ r ∈ Finset.range (m + 1), coeff r G * coeff i ((Y_series R hR0) ^ r) := by
    intro i hi
    have hi1 : i ≤ m := by
      simp only [Finset.mem_range] at hi
      omega
    rw [coeff_subst' (hasSubst_Y R hR0)]
    simp_rw [smul_eq_mul]
    refine finsum_eq_sum_of_support_subset _ fun r hr => ?_
    simp only [Function.mem_support, ne_eq] at hr
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have hlt : i < r := by omega
    rw [coeff_Y_pow_eq_zero_of_lt R hR0 hlt, mul_zero] at hr
    exact hr rfl
  calc
    ∑ i ∈ Finset.range (m + 1), coeff i (G.subst (Y_series R hR0)) * coeff (m - i) (W_series R hR0)
      = ∑ i ∈ Finset.range (m + 1),
          (∑ r ∈ Finset.range (m + 1), coeff r G * coeff i ((Y_series R hR0) ^ r)) *
            coeff (m - i) (W_series R hR0) := by
        refine Finset.sum_congr rfl fun i hi => by rw [hsub i hi]
    _ = ∑ r ∈ Finset.range (m + 1),
          coeff r G *
            ∑ i ∈ Finset.range (m + 1),
              coeff i ((Y_series R hR0) ^ r) * coeff (m - i) (W_series R hR0) := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    _ = ∑ r ∈ Finset.range (m + 1),
          coeff r G * coeff m ((Y_series R hR0) ^ r * W_series R hR0) := by
        refine Finset.sum_congr rfl fun r _ => by
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = ∑ r ∈ Finset.range (m + 1), coeff r G * coeff (m - r) (R ^ (3 * m)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Finset.mem_range] at hr
        by_cases hr0 : r = 0
        · subst hr0
          simp [coeff_zero_eq_constantCoeff, hG0]
        · have hr1 : 1 ≤ r := by omega
          have hrm : r ≤ m := by omega
          rw [coeff_Y_pow_mul_W R hR0 m r hr1]
          simp [hrm]
    _ = coeff m (G * R ^ (3 * m)) := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Lagrange inversion for `G = 1`: `coeff m W = coeff m (R^(3*m))` for `m ≥ 1`. -/
private lemma coeff_W_eq (m : ℕ) (hm : 1 ≤ m) :
    coeff m (W_series R hR0) = coeff m (R ^ (3 * m)) := by
  let G0 : PowerSeries ℚ := -3 * X * derivative ℚ R * R⁻¹
  have hG0 : constantCoeff G0 = 0 := by simp [G0]
  have hRinv : R * R⁻¹ = 1 := mul_inv_cancel_of_const_eq_one hR0
  have hR3inv : R ^ 3 * (R ^ 3)⁻¹ = 1 := mul_inv_cancel_of_const_eq_one (constantCoeff_R_cube R hR0)
  -- First show: X * derivative U = U * (1 + G0)
  have hXU' : X * derivative ℚ (U_series R) = U_series R * (1 + G0) := by
    have hUR : U_series R * R ^ 3 = X := by
      rw [U_series, mul_assoc, inv_mul_cancel_of_const_eq_one (constantCoeff_R_cube R hR0), mul_one]
    have hd := congr_arg (derivative ℚ) hUR
    rw [derivative_mul_eq, derivative_X, derivative_pow] at hd
    push_cast at hd
    -- hd : U * (3 * R^2 * derivative R) + R^3 * derivative U = 1
    have hmul : (X * derivative ℚ (U_series R)) * R ^ 3 = (U_series R * (1 + G0)) * R ^ 3 := by
      calc
        (X * derivative ℚ (U_series R)) * R ^ 3
          = X * (R ^ 3 * derivative ℚ (U_series R)) := by ring
        _ = X * (1 - U_series R * (3 * R ^ 2 * derivative ℚ R)) := by
            congr 1; linear_combination hd
        _ = X - U_series R * (3 * X * derivative ℚ R * R ^ 2) := by ring
        _ = U_series R * R ^ 3 - U_series R * (3 * X * derivative ℚ R * (R⁻¹ * R) * R ^ 2) := by
            rw [hUR, inv_mul_cancel_of_const_eq_one hR0, mul_one]
        _ = U_series R * (1 + (-3 * X * derivative ℚ R * R⁻¹)) * R ^ 3 := by ring
    calc
      X * derivative ℚ (U_series R)
        = (X * derivative ℚ (U_series R)) * (R ^ 3 * (R ^ 3)⁻¹) := by rw [hR3inv, mul_one]
      _ = ((X * derivative ℚ (U_series R)) * R ^ 3) * (R ^ 3)⁻¹ := by ring
      _ = ((U_series R * (1 + G0)) * R ^ 3) * (R ^ 3)⁻¹ := by rw [hmul]
      _ = U_series R * (1 + G0) * (R ^ 3 * (R ^ 3)⁻¹) := by ring
      _ = U_series R * (1 + G0) := by rw [hR3inv, mul_one]
  -- Chain rule on U.subst Y = X gives (1 + G0).subst Y * W = 1
  have h1G0W : (1 + G0).subst (Y_series R hR0) * W_series R hR0 = 1 := by
    have hchain := congr_arg (derivative ℚ) (subst_U_Y R hR0)
    rw [derivative_subst (hasSubst_Y R hR0), derivative_X] at hchain
    have hY_mul : Y_series R hR0 * ((1 + G0).subst (Y_series R hR0) * W_series R hR0) =
        Y_series R hR0 * 1 := by
      have hsub := congr_arg (PowerSeries.subst (Y_series R hR0)) hXU'
      rw [subst_mul (hasSubst_Y R hR0), subst_mul (hasSubst_Y R hR0),
        subst_X (hasSubst_Y R hR0), subst_U_Y R hR0] at hsub
      calc
        Y_series R hR0 * ((1 + G0).subst (Y_series R hR0) * W_series R hR0)
          = (X * (1 + G0).subst (Y_series R hR0)) * ((P_series R hR0) ^ 3 * W_series R hR0) := by
            rw [Y_eq_X_mul_P_cube R hR0]; ring
        _ = (Y_series R hR0 * (derivative ℚ (U_series R)).subst (Y_series R hR0)) *
              derivative ℚ (Y_series R hR0) := by
            rw [← hsub, ← derivative_Y_eq R hR0]
        _ = Y_series R hR0 * ((derivative ℚ (U_series R)).subst (Y_series R hR0) *
              derivative ℚ (Y_series R hR0)) := by ring
        _ = Y_series R hR0 * 1 := by rw [hchain]
    have hY_ne : Y_series R hR0 ≠ 0 := by
      intro h0
      have h1 := coeff_one_Y R hR0
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    exact mul_left_cancel₀ hY_ne hY_mul
  -- Hence G0.subst Y * W = 1 - W
  have hG0W : G0.subst (Y_series R hR0) * W_series R hR0 = 1 - W_series R hR0 := by
    rw [subst_add (hasSubst_Y R hR0), subst_one_eq (hasSubst_Y R hR0), add_mul, one_mul] at h1G0W
    linear_combination h1G0W
  -- Apply lagrange_zero_const to G0 at m ≥ 1
  have hlag := lagrange_zero_const R hR0 G0 hG0 m
  rw [hG0W, map_sub] at hlag
  have h1m : coeff m (1 : PowerSeries ℚ) = 0 := by
    rw [coeff_one]
    simp [show m ≠ 0 by omega]
  rw [h1m, zero_sub] at hlag
  -- Compute RHS: coeff m (G0 * R^(3*m)) = - coeff m (R^(3*m))
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hrhs_eq : (m : ℚ) • (G0 * R ^ (3 * m)) = -(X * derivative ℚ (R ^ (3 * m))) := by
    rw [derivative_pow, Algebra.smul_def, map_natCast]
    have hpow : R⁻¹ * R ^ (3 * m) = R ^ (3 * m - 1) := by
      have h3m : 3 * m = 1 + (3 * m - 1) := by omega
      conv_lhs => rw [h3m, pow_add, pow_one, ← mul_assoc,
        inv_mul_cancel_of_const_eq_one hR0, one_mul]
    calc
      (m : PowerSeries ℚ) * ((-3 * X * derivative ℚ R * R⁻¹) * R ^ (3 * m))
        = -(X * (((3 * m : ℕ) : PowerSeries ℚ) * (R⁻¹ * R ^ (3 * m)) * derivative ℚ R)) := by
          push_cast; ring
      _ = -(X * (((3 * m : ℕ) : PowerSeries ℚ) * R ^ (3 * m - 1) * derivative ℚ R)) := by
          rw [hpow]
  have hrhs_c := congr_arg (coeff m) hrhs_eq
  rw [map_smul, smul_eq_mul, map_neg, coeff_X_mul_derivative] at hrhs_c
  have hrhs : coeff m (G0 * R ^ (3 * m)) = -coeff m (R ^ (3 * m)) := by
    apply mul_left_cancel₀ hm_ne
    linarith
  linarith

/-- Full Lagrange inversion: for ALL `G : PowerSeries ℚ` and `m ≥ 1`,
`coeff m (G.subst Y * W) = coeff m (G * R^(3*m))`. -/
private lemma lagrange_full (G : PowerSeries ℚ) (m : ℕ) (hm : 1 ≤ m) :
    coeff m (G.subst (Y_series R hR0) * W_series R hR0) = coeff m (G * R ^ (3 * m)) := by
  let c : ℚ := constantCoeff G
  let G0 : PowerSeries ℚ := G - C c
  have hG0 : constantCoeff G0 = 0 := by simp [G0, c]
  have hG : G = C c + G0 := by simp [G0]
  rw [hG, subst_add (hasSubst_Y R hR0), subst_C,
    show (MvPowerSeries.C c : PowerSeries ℚ) = C c from rfl, add_mul, add_mul, map_add, map_add,
    lagrange_zero_const R hR0 G0 hG0 m, coeff_C_mul, coeff_C_mul, coeff_W_eq R hR0 m hm]

end LagrangeInversion

/-! ### Step 4: Deducing `P(X) * P(-X) = 1 - X^2` and the recurrence -/

private lemma X_mul_derivative_rescale_neg (f : PowerSeries ℚ) :
    X * derivative ℚ (rescale (-1 : ℚ) f) = rescale (-1 : ℚ) (X * derivative ℚ f) := by
  ext n
  rw [coeff_X_mul_derivative, coeff_rescale, coeff_rescale, coeff_X_mul_derivative]
  ring

private lemma rescale_neg_inv {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    rescale (-1 : ℚ) f⁻¹ = (rescale (-1 : ℚ) f)⁻¹ := by
  have h0 : constantCoeff (rescale (-1 : ℚ) f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, hf]
  have h1 : rescale (-1 : ℚ) f⁻¹ * rescale (-1 : ℚ) f = 1 := by
    rw [← map_mul, inv_mul_cancel_of_const_eq_one hf, map_one]
  calc
    rescale (-1 : ℚ) f⁻¹
      = rescale (-1 : ℚ) f⁻¹ * (rescale (-1 : ℚ) f * (rescale (-1 : ℚ) f)⁻¹) := by
        rw [mul_inv_cancel_of_const_eq_one h0, mul_one]
    _ = (rescale (-1 : ℚ) f⁻¹ * rescale (-1 : ℚ) f) * (rescale (-1 : ℚ) f)⁻¹ := by ring
    _ = (rescale (-1 : ℚ) f)⁻¹ := by rw [h1, one_mul]

private lemma P_mul_P_neg_eq (P : PowerSeries ℚ) (hP0 : constantCoeff P = 1)
    (heven : ∀ n : ℕ, 1 ≤ n → coeff (2 * n) (X * derivative ℚ P * P⁻¹) = -1) :
    P * rescale (-1 : ℚ) P = 1 - X ^ 2 := by
  let Pn := rescale (-1 : ℚ) P
  let L := X * derivative ℚ P * P⁻¹
  have hPn0 : constantCoeff Pn = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, hP0]
  have hPPn0 : constantCoeff (P * Pn) = 1 := by simp [hP0, hPn0]
  have hQ0 : constantCoeff (1 - X ^ 2 : PowerSeries ℚ) = 1 := by simp
  -- Step 4a: X * derivative (P * Pn) = (P * Pn) * (L + rescale (-1) L)
  have hlog : X * derivative ℚ (P * Pn) = (P * Pn) * (L + rescale (-1 : ℚ) L) := by
    have hPinv : P * P⁻¹ = 1 := mul_inv_cancel_of_const_eq_one hP0
    have hPninv : Pn * Pn⁻¹ = 1 := mul_inv_cancel_of_const_eq_one hPn0
    have hLn : rescale (-1 : ℚ) L = X * derivative ℚ Pn * Pn⁻¹ := by
      dsimp only [L, Pn]
      rw [map_mul, ← X_mul_derivative_rescale_neg, rescale_neg_inv hP0]
    rw [derivative_mul_eq, hLn]
    calc
      X * (P * derivative ℚ Pn + Pn * derivative ℚ P)
        = (P * P⁻¹) * (X * derivative ℚ P) * Pn + P * ((Pn * Pn⁻¹) * (X * derivative ℚ Pn)) := by
          rw [hPinv, hPninv]; ring
      _ = (P * Pn) * (X * derivative ℚ P * P⁻¹ + X * derivative ℚ Pn * Pn⁻¹) := by ring
  -- Step 4b: (1 - X^2) * (L + rescale (-1) L) = -2 * X^2
  have hLLn : ∀ k : ℕ, coeff k (L + rescale (-1 : ℚ) L) =
      if k ≠ 0 ∧ Even k then -2 else 0 := by
    intro k
    rw [map_add, coeff_rescale]
    by_cases hk0 : k = 0
    · subst hk0
      simp [L, coeff_zero_eq_constantCoeff]
    · rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hn1 : 1 ≤ n := by omega
        have hev : Even k := ⟨n, hn⟩
        have h2n : k = 2 * n := by omega
        simp only [hk0, ne_eq, not_false_eq_true, hev, and_self, ↓reduceIte]
        rw [h2n, show (-1 : ℚ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_mul, heven n hn1]
        ring
      · have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr ⟨n, hn⟩
        simp only [hnot, and_false, ↓reduceIte]
        rw [hn, pow_add, pow_mul]
        norm_num
  have hQ_mul : (1 - X ^ 2 : PowerSeries ℚ) * (L + rescale (-1 : ℚ) L) = -2 * X ^ 2 := by
    ext k
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
    have h2X : coeff k (-2 * X ^ 2 : PowerSeries ℚ) = if k = 2 then -2 else 0 := by
      have : (-2 * X ^ 2 : PowerSeries ℚ) = (-2 : ℚ) • (X ^ 2 : PowerSeries ℚ) := by
        rw [Algebra.smul_def, map_neg, map_ofNat]
      rw [this, map_smul, coeff_X_pow, smul_eq_mul]
      split_ifs <;> ring
    rw [h2X, hLLn k]
    by_cases hk2 : k < 2
    · have hk2' : ¬ 2 ≤ k := by omega
      simp only [hk2', ↓reduceIte, sub_zero]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    · have hk2' : 2 ≤ k := by omega
      simp only [hk2', ↓reduceIte, hLLn (k - 2)]
      by_cases hkeq : k = 2
      · subst hkeq; simp
      · have hk0 : k ≠ 0 := by omega
        have hk20 : k - 2 ≠ 0 := by omega
        have hev_iff : Even (k - 2) ↔ Even k := by
          constructor
          · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
          · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
        simp only [hk0, hk20, hkeq, ne_eq, not_false_eq_true, true_and, ↓reduceIte, hev_iff]
        split_ifs <;> ring
  -- Step 4c: derivative ((P * Pn) * (1 - X^2)⁻¹) = 0
  have hX_deriv :
      X * ((1 - X ^ 2 : PowerSeries ℚ) * derivative ℚ (P * Pn) -
        (P * Pn) * derivative ℚ (1 - X ^ 2 : PowerSeries ℚ)) = 0 := by
    have hdQ : X * derivative ℚ (1 - X ^ 2 : PowerSeries ℚ) = -2 * X ^ 2 := by
      rw [map_sub, derivative_one, derivative_pow, derivative_X]
      push_cast
      ring
    calc
      X * ((1 - X ^ 2 : PowerSeries ℚ) * derivative ℚ (P * Pn) -
          (P * Pn) * derivative ℚ (1 - X ^ 2 : PowerSeries ℚ))
        = (1 - X ^ 2 : PowerSeries ℚ) * (X * derivative ℚ (P * Pn)) -
            (P * Pn) * (X * derivative ℚ (1 - X ^ 2 : PowerSeries ℚ)) := by ring
      _ = (P * Pn) * ((1 - X ^ 2 : PowerSeries ℚ) * (L + rescale (-1 : ℚ) L)) -
            (P * Pn) * (-2 * X ^ 2) := by rw [hlog, hdQ]; ring
      _ = 0 := by rw [hQ_mul, sub_self]
  have hX_ne : (X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
  have hderiv_eq : (1 - X ^ 2 : PowerSeries ℚ) * derivative ℚ (P * Pn) =
      (P * Pn) * derivative ℚ (1 - X ^ 2 : PowerSeries ℚ) := by
    have h0 := (mul_eq_zero.mp hX_deriv).resolve_left hX_ne
    exact sub_eq_zero.mp h0
  have hquot_deriv : derivative ℚ ((P * Pn) * (1 - X ^ 2 : PowerSeries ℚ)⁻¹) = 0 := by
    rw [derivative_mul_eq, derivative_inv']
    have hQinv : (1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 2 : PowerSeries ℚ)⁻¹ = 1 :=
      mul_inv_cancel_of_const_eq_one hQ0
    calc
      P * Pn * (-((1 - X ^ 2 : PowerSeries ℚ)⁻¹ ^ 2) * derivative ℚ (1 - X ^ 2)) +
          (1 - X ^ 2 : PowerSeries ℚ)⁻¹ * derivative ℚ (P * Pn)
        = ((1 - X ^ 2 : PowerSeries ℚ) * derivative ℚ (P * Pn) -
            (P * Pn) * derivative ℚ (1 - X ^ 2 : PowerSeries ℚ)) *
            (1 - X ^ 2 : PowerSeries ℚ)⁻¹ ^ 2 := by
          calc
            P * Pn * (-((1 - X ^ 2 : PowerSeries ℚ)⁻¹ ^ 2) * derivative ℚ (1 - X ^ 2)) +
                (1 - X ^ 2 : PowerSeries ℚ)⁻¹ * derivative ℚ (P * Pn)
              = P * Pn * (-((1 - X ^ 2 : PowerSeries ℚ)⁻¹ ^ 2) * derivative ℚ (1 - X ^ 2)) +
                ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 2 : PowerSeries ℚ)⁻¹) *
                  (1 - X ^ 2 : PowerSeries ℚ)⁻¹ * derivative ℚ (P * Pn) := by
                rw [hQinv, one_mul]
            _ = _ := by ring
      _ = 0 := by rw [hderiv_eq, sub_self, zero_mul]
  have hquot_eq_one : (P * Pn) * (1 - X ^ 2 : PowerSeries ℚ)⁻¹ = 1 := by
    apply derivative.ext
    · rw [hquot_deriv, derivative_one]
    · simp [hPPn0, constantCoeff_inv_of_const_eq_one hQ0]
  calc
    P * Pn = ((P * Pn) * (1 - X ^ 2 : PowerSeries ℚ)⁻¹) * (1 - X ^ 2 : PowerSeries ℚ) := by
      rw [mul_assoc, inv_mul_cancel_of_const_eq_one hQ0, mul_one]
    _ = 1 - X ^ 2 := by rw [hquot_eq_one, one_mul]

private lemma coeff_odd_P_inv (P : PowerSeries ℚ) (hP0 : constantCoeff P = 1)
    (hPPn : P * rescale (-1 : ℚ) P = 1 - X ^ 2) (n : ℕ) :
    coeff (2 * n + 1) P⁻¹ = -∑ k ∈ Finset.range (n + 1), coeff (2 * k + 1) P := by
  have hrel : rescale (-1 : ℚ) P = P⁻¹ - X ^ 2 * P⁻¹ := by
    calc
      rescale (-1 : ℚ) P = (P⁻¹ * P) * rescale (-1 : ℚ) P := by
        rw [inv_mul_cancel_of_const_eq_one hP0, one_mul]
      _ = P⁻¹ * (P * rescale (-1 : ℚ) P) := by ring
      _ = P⁻¹ * (1 - X ^ 2) := by rw [hPPn]
      _ = P⁻¹ - X ^ 2 * P⁻¹ := by ring
  induction n with
  | zero =>
    have h1 := congr_arg (coeff 1) hrel
    rw [coeff_rescale, map_sub, coeff_X_pow_mul'] at h1
    simp only [pow_one, neg_mul, one_mul, show ¬ 2 ≤ 1 by omega, ↓reduceIte, sub_zero] at h1
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add]
    linarith
  | succ n ih =>
    have h1 := congr_arg (coeff (2 * (n + 1) + 1)) hrel
    rw [coeff_rescale, map_sub, coeff_X_pow_mul'] at h1
    have hge : 2 ≤ 2 * (n + 1) + 1 := by omega
    have hsub : 2 * (n + 1) + 1 - 2 = 2 * n + 1 := by omega
    have hneg : (-1 : ℚ) ^ (2 * (n + 1) + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    simp only [hge, ↓reduceIte, hsub, hneg, neg_mul, one_mul] at h1
    rw [Finset.sum_range_succ]
    linarith

private lemma coeff_one_P (R : PowerSeries ℚ) (hR0 : constantCoeff R = 1)
    (hR1 : coeff 1 R = 1 / 2) :
    coeff 1 (P_series R hR0) = 1 / 2 := by
  rw [P_series, coeff_subst' (hasSubst_Y R hR0)]
  simp_rw [smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hY0 : coeff 1 ((Y_series R hR0) ^ 0) = 0 := by simp [coeff_one]
    rw [hY0, mul_zero, zero_add, pow_one, hR1, coeff_one_Y R hR0, mul_one]
  · intro r hr
    simp only [Function.mem_support, ne_eq] at hr
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have hlt : 1 < r := by omega
    rw [coeff_Y_pow_eq_zero_of_lt R hR0 hlt, mul_zero] at hr
    exact hr rfl

private theorem main_proof :
    ∀ A : PowerSeries ℚ,
      PowerSeries.constantCoeff A = 1 → PowerSeries.coeff 1 A = 1 →
      (∀ n : ℕ, 1 ≤ n → PowerSeries.coeff (2 * n) (A ^ (3 * n)) = -3) →
      (∀ n : ℕ, 1 ≤ n →
        PowerSeries.coeff (2 * n + 1) (A ^ (3 * n + 1)) =
          PowerSeries.coeff (2 * n + 1) (A ^ (3 * n + 2))) →
      ∀ n : ℕ, 1 ≤ n →
        PowerSeries.coeff (2 * n + 1) (A ^ (3 * n + 1)) =
          (3 * (n : ℚ) + 1) * ∏ k ∈ Finset.Icc 1 n, (3 * (k : ℚ) + 2) := by
  intro A hA0 hA1 hEven hEq
  obtain ⟨R, hR0, hR1, hR2⟩ := exists_sqrt A hA0 hA1
  let Y := Y_series R hR0
  let P := P_series R hR0
  let W := W_series R hR0
  have hP0 : constantCoeff P = 1 := constantCoeff_P R hR0
  have hP1 : coeff 1 P = 1 / 2 := coeff_one_P R hR0 hR1
  have hPinv : P * P⁻¹ = 1 := mul_inv_cancel_of_const_eq_one hP0
  -- Deduce coeff (2*n) (X * P' * P⁻¹) = -1 for n ≥ 1
  have hL_even : ∀ n : ℕ, 1 ≤ n → coeff (2 * n) (X * derivative ℚ P * P⁻¹) = -1 := by
    intro n hn
    have hW := coeff_W_eq R hR0 (2 * n) (by omega)
    have hRpow : R ^ (3 * (2 * n)) = A ^ (3 * n) := by
      rw [← hR2, ← pow_mul]
      congr 1
      omega
    rw [hRpow, hEven n hn] at hW
    have hW_def : coeff (2 * n) W = 3 * coeff (2 * n) (X * derivative ℚ P * P⁻¹) := by
      dsimp only [W, W_series]
      rw [map_add, coeff_one]
      simp only [show 2 * n ≠ 0 by omega, ↓reduceIte, zero_add]
      have h3 : (3 * X * derivative ℚ P * P⁻¹ : PowerSeries ℚ) =
          (3 : ℚ) • (X * derivative ℚ P * P⁻¹) := by
        rw [Algebra.smul_def, map_ofNat]
        ring
      rw [h3, map_smul, smul_eq_mul]
    linarith
  -- Deduce P * P(-X) = 1 - X^2 and coeff (2n+1) P⁻¹ = - S n
  have hPPn : P * rescale (-1 : ℚ) P = 1 - X ^ 2 := P_mul_P_neg_eq P hP0 hL_even
  let p : ℕ → ℚ := fun n => coeff (2 * n + 1) P
  let S : ℕ → ℚ := fun n => ∑ k ∈ Finset.range (n + 1), p k
  have hPinv_odd : ∀ n : ℕ, coeff (2 * n + 1) P⁻¹ = -S n :=
    fun n => coeff_odd_P_inv P hP0 hPPn n
  -- Apply Lagrange inversion at m = 2*n + 1 with G = R and G = R⁻¹
  have hA_3n2 : ∀ n : ℕ, 1 ≤ n →
      coeff (2 * n + 1) (A ^ (3 * n + 2)) = (6 * (n : ℚ) + 4) * p n := by
    intro n hn
    have hlag := lagrange_full R hR0 R (2 * n + 1) (by omega)
    have hRpow : R * R ^ (3 * (2 * n + 1)) = A ^ (3 * n + 2) := by
      rw [← pow_succ', ← hR2, ← pow_mul]
      congr 1
      omega
    have hPW : R.subst Y * W = P + (3 : ℚ) • (X * derivative ℚ P) := by
      change P * (1 + 3 * X * derivative ℚ P * P⁻¹) = P + (3 : ℚ) • (X * derivative ℚ P)
      rw [Algebra.smul_def, map_ofNat]
      calc
        P * (1 + 3 * X * derivative ℚ P * P⁻¹)
          = P + 3 * (P * P⁻¹) * (X * derivative ℚ P) := by ring
        _ = P + 3 * (X * derivative ℚ P) := by rw [hPinv, mul_one]
    rw [hRpow, hPW, map_add, map_smul, coeff_X_mul_derivative, smul_eq_mul] at hlag
    push_cast at hlag
    dsimp only [p]
    linarith
  have hA_3n1 : ∀ n : ℕ, 1 ≤ n →
      coeff (2 * n + 1) (A ^ (3 * n + 1)) = (6 * (n : ℚ) + 2) * S n := by
    intro n hn
    have hlag := lagrange_full R hR0 R⁻¹ (2 * n + 1) (by omega)
    have hRpow : R⁻¹ * R ^ (3 * (2 * n + 1)) = A ^ (3 * n + 1) := by
      have h1 : 3 * (2 * n + 1) = 1 + 2 * (3 * n + 1) := by omega
      rw [h1, pow_add, pow_one, ← mul_assoc, inv_mul_cancel_of_const_eq_one hR0, one_mul,
        pow_mul, hR2]
    have hRinv_sub : R⁻¹.subst Y = P⁻¹ :=
      subst_inv_of_const_eq_one (hasSubst_Y R hR0) (constantCoeff_Y R hR0) hR0
    have hPinvW : R⁻¹.subst Y * W = P⁻¹ - (3 : ℚ) • (X * derivative ℚ P⁻¹) := by
      rw [hRinv_sub]
      change P⁻¹ * (1 + 3 * X * derivative ℚ P * P⁻¹) = P⁻¹ - (3 : ℚ) • (X * derivative ℚ P⁻¹)
      rw [derivative_inv' P, Algebra.smul_def, map_ofNat]
      ring
    rw [hRpow, hPinvW, map_sub, map_smul, coeff_X_mul_derivative, smul_eq_mul, hPinv_odd n] at hlag
    push_cast at hlag
    linarith
  -- Recurrence: S n = (3 * n + 2) * S (n - 1) for n ≥ 1
  have hS_rec : ∀ n : ℕ, 1 ≤ n → S n = (3 * (n : ℚ) + 2) * S (n - 1) := by
    intro n hn
    have h1 := hEq n hn
    rw [hA_3n1 n hn, hA_3n2 n hn] at h1
    have hp_diff : p n = S n - S (n - 1) := by
      dsimp only [S]
      have hn' : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hn', Finset.sum_range_succ, ← hn']
      rw [← hn']
      ring
    rw [hp_diff] at h1
    linarith
  -- Closed form for S n by induction on n
  have hS_closed : ∀ n : ℕ, S n = (1 / 2) * ∏ k ∈ Finset.Icc 1 n, (3 * (k : ℚ) + 2) := by
    intro n
    induction n with
    | zero =>
      simp [S, p, hP1]
    | succ n ih =>
      rw [hS_rec (n + 1) (by omega), Nat.add_sub_cancel, ih]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert hnot]
      push_cast
      ring
  -- Final conclusion
  intro n hn
  rw [hA_3n1 n hn, hS_closed n]
  ring

end OMA.A376225Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a376225.main :=
  OMA.A376225Proof.main_proof

