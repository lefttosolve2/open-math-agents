import OMAStatements.S_oeis_a279586
import Mathlib

/-!
# Proof of OEIS A279586

We prove that the truncated continued fractions `1 + (T N 1)⁻¹` stabilise coefficientwise
to `num * den⁻¹` in `PowerSeries ℚ`, where `num` has coefficients `⌊(n + 1) * φ^2⌋₊`
and `den` has coefficients `⌊(n + 1) * φ⌋₊`.

The proof proceeds in four steps:
1. Using `φ^2 = φ + 1`, we show `num * den⁻¹ = 1 + ((1 - X)^2 * den)⁻¹`.
2. Defining convergents `P m`, `Q m` via the Fibonacci-shifted recurrence
   `P (m + 2) = P (m + 1) + X ^ (Nat.fib (m + 2)) * P m`, we prove
   `T m 1 = P m * (Q m)⁻¹` and `(1 - X) * Q m = 1 - X ^ (Nat.fib (m + 1))`.
3. Using the exact Fibonacci-Sturmian shift identity `⌊(j + F_{m+2}) φ⌋₊ = ⌊j φ⌋₊ + F_{m+3}`
   for `1 ≤ j ≤ F_{m+1}` (proved via the norm in `ℤ[φ]`), we establish the exact
   coefficients of `P m`, showing `coeff k (P m) = coeff k ((1 - X) * den)` for all `k < F_{m+1}`.
4. Combining these yields `coeff k (T m 1) = coeff k ((1 - X)^2 * den)` for all `k < F_{m+1}`,
   which implies the desired coefficientwise stabilisation of `1 + (T N 1)⁻¹`.
-/

namespace OMA.A279586Proof

open OMA.S_oeis_a279586
open PowerSeries

private noncomputable def omx : PowerSeries ℚ := 1 - PowerSeries.X

private lemma coeff_omx_mul (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (omx * f) = if n = 0 then coeff 0 f else coeff n f - coeff (n - 1) f := by
  rw [omx, sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k => simp [coeff_succ_X_mul]

private lemma coeff_mul_eq_zero_of_lt {f g : PowerSeries ℚ} {n : ℕ}
    (hf : ∀ k ≤ n, coeff k f = 0) : ∀ k ≤ n, coeff k (f * g) = 0 := by
  intro k hk
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = k := by simpa using hp
  rw [hf p.1 (by omega), zero_mul]

private lemma inv_mul_eq_one_of_const_eq_one {f : PowerSeries ℚ}
    (hf : constantCoeff f = 1) : f * f⁻¹ = 1 := by
  exact PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero)

private lemma eq_inv_of_mul_eq_one {f g : PowerSeries ℚ}
    (hf : constantCoeff f = 1) (h : g * f = 1) : g = f⁻¹ := by
  calc g = g * 1 := (mul_one g).symm
    _ = g * (f * f⁻¹) := by rw [inv_mul_eq_one_of_const_eq_one hf]
    _ = (g * f) * f⁻¹ := by ring
    _ = f⁻¹ := by rw [h, one_mul]

private lemma coeff_inv_eq_of_eq_le {f g : PowerSeries ℚ} {n : ℕ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (heq : ∀ k ≤ n, coeff k f = coeff k g) :
    coeff n f⁻¹ = coeff n g⁻¹ := by
  have hsub : f⁻¹ - g⁻¹ = (g - f) * (f⁻¹ * g⁻¹) := by
    have h1 := inv_mul_eq_one_of_const_eq_one hf
    have h2 := inv_mul_eq_one_of_const_eq_one hg
    calc f⁻¹ - g⁻¹ = f⁻¹ * (g * g⁻¹) - (f * f⁻¹) * g⁻¹ := by rw [h1, h2, mul_one, one_mul]
      _ = (g - f) * (f⁻¹ * g⁻¹) := by ring
  have hzero : coeff n (f⁻¹ - g⁻¹) = 0 := by
    rw [hsub]
    apply coeff_mul_eq_zero_of_lt (n := n) _ n le_rfl
    intro k hk
    rw [map_sub, heq k hk, sub_self]
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

/-! ### Part 1: Golden ratio and Fibonacci-Sturmian identities -/

private lemma phi_pos : (0 : ℝ) < Real.goldenRatio := by
  rw [Real.goldenRatio]
  positivity

private lemma phi_gt_one : (1 : ℝ) < Real.goldenRatio := by
  rw [Real.goldenRatio]
  have h : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma phi_lt_two : Real.goldenRatio < 2 := by
  rw [Real.goldenRatio]
  have h : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma floor_phi : ⌊Real.goldenRatio⌋₊ = 1 := by
  exact Nat.floor_eq_iff (le_of_lt phi_pos) |>.mpr
    ⟨by norm_num; linarith [phi_gt_one], by norm_num; linarith [phi_lt_two]⟩

private lemma phi_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := by
  rw [Real.goldenRatio]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma psi_sq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := by
  rw [Real.goldenConj]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma phi_add_psi : Real.goldenRatio + Real.goldenConj = 1 := by
  rw [Real.goldenRatio, Real.goldenConj]; ring

private lemma phi_sub_psi : Real.goldenRatio - Real.goldenConj = Real.sqrt 5 := by
  rw [Real.goldenRatio, Real.goldenConj]; ring

private lemma phi_mul_psi : Real.goldenRatio * Real.goldenConj = -1 := by
  rw [Real.goldenRatio, Real.goldenConj]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma psi_eq_neg_inv : Real.goldenConj = -Real.goldenRatio⁻¹ := by
  have hne : Real.goldenRatio ≠ 0 := ne_of_gt phi_pos
  apply mul_left_cancel₀ hne
  rw [phi_mul_psi, mul_neg, mul_inv_cancel₀ hne]

private lemma inv_phi_sq : Real.goldenRatio⁻¹ ^ 2 = 2 - Real.goldenRatio := by
  have hne : Real.goldenRatio ≠ 0 := ne_of_gt phi_pos
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  rw [← mul_pow, mul_inv_cancel₀ hne, one_pow, phi_sq]
  linear_combination phi_sq

private lemma inv_phi_cube : Real.goldenRatio⁻¹ ^ 3 = 2 * Real.goldenRatio - 3 := by
  have hne : Real.goldenRatio ≠ 0 := ne_of_gt phi_pos
  apply mul_left_cancel₀ (pow_ne_zero 3 hne)
  rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
  have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
    linear_combination (Real.goldenRatio + 1) * phi_sq
  rw [h3]
  linear_combination -4 * phi_sq

private lemma fib_mul_phi (k : ℕ) :
    (Nat.fib k : ℝ) * Real.goldenRatio = (Nat.fib (k + 1) : ℝ) - Real.goldenConj ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 =>
      have hf2 : Nat.fib (1 + 1) = 1 := Nat.fib_two
      rw [hf2]
      simp only [Nat.fib_one, Nat.cast_one, one_mul, pow_one]
      linarith [phi_add_psi]
    | m + 2 =>
      have h0 := ih m (by omega)
      have h1 := ih (m + 1) (by omega)
      have hf1 : (Nat.fib (m + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
        exact_mod_cast Nat.fib_add_two
      have hf2 : (Nat.fib (m + 3) : ℝ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
        exact_mod_cast Nat.fib_add_two
      rw [hf1, hf2, add_mul, h0, h1]
      have hp : Real.goldenConj ^ (m + 2) = Real.goldenConj ^ m * Real.goldenConj ^ 2 := by ring
      rw [hp, psi_sq]
      ring

private lemma binet (k : ℕ) :
    (Nat.fib k : ℝ) * Real.sqrt 5 = Real.goldenRatio ^ k - Real.goldenConj ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 =>
      simp only [Nat.fib_one, Nat.cast_one, one_mul, pow_one]
      linarith [phi_sub_psi]
    | m + 2 =>
      have h0 := ih m (by omega)
      have h1 := ih (m + 1) (by omega)
      have hf : (Nat.fib (m + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
        exact_mod_cast Nat.fib_add_two
      rw [hf, add_mul, h0, h1]
      have hp1 : Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ m * Real.goldenRatio ^ 2 := by ring
      have hp2 : Real.goldenConj ^ (m + 2) = Real.goldenConj ^ m * Real.goldenConj ^ 2 := by ring
      rw [hp1, hp2, phi_sq, psi_sq]
      ring

private lemma abs_psi : |Real.goldenConj| = Real.goldenRatio⁻¹ := by
  rw [psi_eq_neg_inv, abs_neg, abs_of_pos (inv_pos.mpr phi_pos)]

private lemma inv_phi_lt_one : Real.goldenRatio⁻¹ < 1 := by
  rw [inv_lt_one_iff₀]
  right
  exact phi_gt_one

private lemma norm_ne_zero (j : ℕ) (hj : 1 ≤ j) (a : ℤ) :
    a ^ 2 - (j : ℤ) * a - (j : ℤ) ^ 2 ≠ 0 := by
  intro h
  have hsq : (2 * a - (j : ℤ)) ^ 2 = 5 * (j : ℤ) ^ 2 := by linarith
  have hirr : Irrational (Real.sqrt 5) := by
    exact irrational_sqrt_natCast_iff.mpr (by
      intro ⟨k, hk⟩
      have : k ≤ 2 ∨ k ≥ 3 := by omega
      rcases this with h1 | h2 <;> nlinarith)
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hreal : (2 * (a : ℝ) - (j : ℝ)) ^ 2 = 5 * (j : ℝ) ^ 2 := by exact_mod_cast hsq
  have hdiv : ((2 * (a : ℝ) - (j : ℝ)) / (j : ℝ)) ^ 2 = 5 := by
    field_simp
    linarith
  have hsqrt : |(2 * (a : ℝ) - (j : ℝ)) / (j : ℝ)| = Real.sqrt 5 := by
    rw [← Real.sqrt_sq_eq_abs, hdiv]
  rcases abs_cases ((2 * (a : ℝ) - (j : ℝ)) / (j : ℝ)) with ⟨heq, _⟩ | ⟨heq, _⟩
  · apply hirr
    refine ⟨(2 * a - (j : ℤ) : ℚ) / (j : ℚ), ?_⟩
    push_cast
    linarith
  · apply hirr
    refine ⟨-((2 * a - (j : ℤ) : ℚ) / (j : ℚ)), ?_⟩
    push_cast
    linarith

private lemma dist_j_phi_gt (m j : ℕ) (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ Nat.fib (m + 1))
    (a : ℤ) : Real.goldenRatio⁻¹ ^ (m + 2) < |(j : ℝ) * Real.goldenRatio - (a : ℝ)| := by
  by_contra hle
  push Not at hle
  have hnorm_ne : a ^ 2 - (j : ℤ) * a - (j : ℤ) ^ 2 ≠ 0 := norm_ne_zero j hj1 a
  have hnorm_ge : (1 : ℝ) ≤ |((a ^ 2 - (j : ℤ) * a - (j : ℤ) ^ 2 : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |a ^ 2 - (j : ℤ) * a - (j : ℤ) ^ 2| := Int.one_le_abs hnorm_ne
    exact_mod_cast h1
  have hfac : ((a ^ 2 - (j : ℤ) * a - (j : ℤ) ^ 2 : ℤ) : ℝ) =
      ((j : ℝ) * Real.goldenRatio - (a : ℝ)) * ((j : ℝ) * Real.goldenConj - (a : ℝ)) := by
    push_cast
    linear_combination (j : ℝ) * (a : ℝ) * phi_add_psi - (j : ℝ) ^ 2 * phi_mul_psi
  rw [hfac, abs_mul] at hnorm_ge
  have hconj_eq : (j : ℝ) * Real.goldenConj - (a : ℝ) =
      ((j : ℝ) * Real.goldenRatio - (a : ℝ)) - (j : ℝ) * Real.sqrt 5 := by
    linear_combination -(j : ℝ) * phi_sub_psi
  have hconj_le : |(j : ℝ) * Real.goldenConj - (a : ℝ)| ≤
      Real.goldenRatio⁻¹ ^ (m + 2) + (j : ℝ) * Real.sqrt 5 := by
    rw [hconj_eq]
    have hjs : 0 ≤ (j : ℝ) * Real.sqrt 5 := mul_nonneg (Nat.cast_nonneg j) (Real.sqrt_nonneg 5)
    calc |((j : ℝ) * Real.goldenRatio - (a : ℝ)) - (j : ℝ) * Real.sqrt 5|
        ≤ |(j : ℝ) * Real.goldenRatio - (a : ℝ)| + |(j : ℝ) * Real.sqrt 5| := abs_sub _ _
      _ = |(j : ℝ) * Real.goldenRatio - (a : ℝ)| + (j : ℝ) * Real.sqrt 5 := by
          rw [abs_of_nonneg hjs]
      _ ≤ Real.goldenRatio⁻¹ ^ (m + 2) + (j : ℝ) * Real.sqrt 5 := by linarith
  have hfib_le : (j : ℝ) * Real.sqrt 5 ≤
      Real.goldenRatio ^ (m + 1) + Real.goldenRatio⁻¹ ^ (m + 1) := by
    have hjr : (j : ℝ) ≤ (Nat.fib (m + 1) : ℝ) := by exact_mod_cast hj2
    have h1 : (j : ℝ) * Real.sqrt 5 ≤ (Nat.fib (m + 1) : ℝ) * Real.sqrt 5 :=
      mul_le_mul_of_nonneg_right hjr (Real.sqrt_nonneg 5)
    rw [binet (m + 1)] at h1
    have h2 : -Real.goldenConj ^ (m + 1) ≤ Real.goldenRatio⁻¹ ^ (m + 1) := by
      calc -Real.goldenConj ^ (m + 1) ≤ |Real.goldenConj ^ (m + 1)| := neg_le_abs _
        _ = |Real.goldenConj| ^ (m + 1) := abs_pow _ _
        _ = Real.goldenRatio⁻¹ ^ (m + 1) := by rw [abs_psi]
    linarith
  have hprod : (1 : ℝ) ≤ Real.goldenRatio⁻¹ ^ (m + 2) *
      (Real.goldenRatio ^ (m + 1) + Real.goldenRatio⁻¹ ^ (m + 1) + Real.goldenRatio⁻¹ ^ (m + 2)) := by
    calc (1 : ℝ) ≤ |(j : ℝ) * Real.goldenRatio - (a : ℝ)| * |(j : ℝ) * Real.goldenConj - (a : ℝ)| := hnorm_ge
      _ ≤ Real.goldenRatio⁻¹ ^ (m + 2) *
          (Real.goldenRatio ^ (m + 1) + Real.goldenRatio⁻¹ ^ (m + 1) + Real.goldenRatio⁻¹ ^ (m + 2)) := by
          apply mul_le_mul hle (by linarith) (abs_nonneg _) (by positivity)
  have hinv_pos : (0 : ℝ) < Real.goldenRatio⁻¹ := inv_pos.mpr phi_pos
  have hpow_cancel : Real.goldenRatio⁻¹ ^ (m + 2) * Real.goldenRatio ^ (m + 1) = Real.goldenRatio⁻¹ := by
    rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt phi_pos), one_pow, mul_one]
  have hpow5 : Real.goldenRatio⁻¹ ^ (m + 2) * Real.goldenRatio⁻¹ ^ (m + 1) ≤ Real.goldenRatio⁻¹ ^ 5 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (le_of_lt hinv_pos) (le_of_lt inv_phi_lt_one) (by omega)
  have hpow6 : Real.goldenRatio⁻¹ ^ (m + 2) * Real.goldenRatio⁻¹ ^ (m + 2) ≤ Real.goldenRatio⁻¹ ^ 6 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (le_of_lt hinv_pos) (le_of_lt inv_phi_lt_one) (by omega)
  have hsum_lt : Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ ^ 5 + Real.goldenRatio⁻¹ ^ 6 < 1 := by
    have hinv_le : Real.goldenRatio⁻¹ < 2 / 3 := by
      rw [inv_lt_comm₀ phi_pos (by norm_num)]
      rw [Real.goldenRatio]
      have h5 : (2 : ℝ) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    have h5lt : Real.goldenRatio⁻¹ ^ 5 < 32 / 243 :=
      lt_of_lt_of_eq (pow_lt_pow_left₀ hinv_le (le_of_lt hinv_pos) (by norm_num)) (by norm_num)
    have h6lt : Real.goldenRatio⁻¹ ^ 6 < 64 / 729 :=
      lt_of_lt_of_eq (pow_lt_pow_left₀ hinv_le (le_of_lt hinv_pos) (by norm_num)) (by norm_num)
    linarith
  have hexp : Real.goldenRatio⁻¹ ^ (m + 2) *
      (Real.goldenRatio ^ (m + 1) + Real.goldenRatio⁻¹ ^ (m + 1) + Real.goldenRatio⁻¹ ^ (m + 2)) =
      Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ ^ (m + 2) * Real.goldenRatio⁻¹ ^ (m + 1) +
      Real.goldenRatio⁻¹ ^ (m + 2) * Real.goldenRatio⁻¹ ^ (m + 2) := by
    rw [mul_add, mul_add, hpow_cancel]
  linarith

private lemma floor_shift (m j : ℕ) (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ Nat.fib (m + 1)) :
    ⌊((j + Nat.fib (m + 2) : ℕ) : ℝ) * Real.goldenRatio⌋₊ =
      ⌊(j : ℝ) * Real.goldenRatio⌋₊ + Nat.fib (m + 3) := by
  have hnonneg : (0 : ℝ) ≤ (j : ℝ) * Real.goldenRatio := by positivity
  set k := ⌊(j : ℝ) * Real.goldenRatio⌋₊
  have hk_le : (k : ℝ) ≤ (j : ℝ) * Real.goldenRatio := Nat.floor_le hnonneg
  have hk_lt : (j : ℝ) * Real.goldenRatio < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdist1 : Real.goldenRatio⁻¹ ^ (m + 2) < (j : ℝ) * Real.goldenRatio - (k : ℝ) := by
    have := dist_j_phi_gt m j hm hj1 hj2 (k : ℤ)
    rw [Int.cast_natCast, abs_of_nonneg (by linarith)] at this
    exact this
  have hdist2 : Real.goldenRatio⁻¹ ^ (m + 2) < ((k : ℝ) + 1) - (j : ℝ) * Real.goldenRatio := by
    have := dist_j_phi_gt m j hm hj1 hj2 ((k + 1 : ℕ) : ℤ)
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, abs_of_neg (by linarith)] at this
    linarith
  have hfib : ((j + Nat.fib (m + 2) : ℕ) : ℝ) * Real.goldenRatio =
      (j : ℝ) * Real.goldenRatio + (Nat.fib (m + 3) : ℝ) - Real.goldenConj ^ (m + 2) := by
    push_cast
    rw [add_mul, fib_mul_phi (m + 2)]
    ring
  have habs_psi : |Real.goldenConj ^ (m + 2)| = Real.goldenRatio⁻¹ ^ (m + 2) := by
    rw [abs_pow, abs_psi]
  have hpsi_bd1 : -Real.goldenRatio⁻¹ ^ (m + 2) ≤ Real.goldenConj ^ (m + 2) := by
    rw [← habs_psi]; exact neg_abs_le _
  have hpsi_bd2 : Real.goldenConj ^ (m + 2) ≤ Real.goldenRatio⁻¹ ^ (m + 2) := by
    rw [← habs_psi]; exact le_abs_self _
  have hnonneg' : (0 : ℝ) ≤ (j : ℝ) * Real.goldenRatio + (Nat.fib (m + 3) : ℝ) - Real.goldenConj ^ (m + 2) := by
    have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hfn : (0 : ℝ) ≤ (Nat.fib (m + 3) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [hfib]
  apply Nat.floor_eq_iff hnonneg' |>.mpr
  constructor
  · push_cast; linarith
  · push_cast; linarith

private noncomputable def d (n : ℕ) : ℚ :=
  ((⌊((n : ℝ) + 1) * Real.goldenRatio⌋₊ : ℕ) : ℚ) - ((⌊(n : ℝ) * Real.goldenRatio⌋₊ : ℕ) : ℚ)

private lemma d_zero : d 0 = 1 := by
  simp only [d, Nat.cast_zero, zero_add, one_mul, zero_mul, Nat.floor_zero, floor_phi]
  norm_num

private lemma d_fib (m : ℕ) :
    d (Nat.fib (m + 2)) = if m % 2 = 0 then 2 else 1 := by
  rw [d]
  have hfib := fib_mul_phi (m + 2)
  have hinv_pos : (0 : ℝ) < Real.goldenRatio⁻¹ := inv_pos.mpr phi_pos
  have hpow_le2 : Real.goldenRatio⁻¹ ^ (m + 2) ≤ Real.goldenRatio⁻¹ ^ 2 :=
    pow_le_pow_of_le_one (le_of_lt hinv_pos) (le_of_lt inv_phi_lt_one) (by omega)
  have hinv_sq := inv_phi_sq
  have hphi_gt : (3 : ℝ) / 2 < Real.goldenRatio := by
    rw [Real.goldenRatio]
    have h5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  split_ifs with heven
  · have hm_even : Even (m + 2) := by
      rw [Nat.even_iff]; omega
    have hpsi_pow : Real.goldenConj ^ (m + 2) = Real.goldenRatio⁻¹ ^ (m + 2) := by
      rw [psi_eq_neg_inv, hm_even.neg_pow]
    have hf3_pos : 1 ≤ Nat.fib (m + 3) := Nat.fib_pos.mpr (by omega)
    have hf3_ge1 : (1 : ℝ) ≤ (Nat.fib (m + 3) : ℝ) := by exact_mod_cast hf3_pos
    have hfl1 : ⌊(Nat.fib (m + 2) : ℝ) * Real.goldenRatio⌋₊ = Nat.fib (m + 3) - 1 := by
      rw [hfib, hpsi_pow]
      apply Nat.floor_eq_iff (by linarith [pow_pos hinv_pos (m + 2)]) |>.mpr
      rw [Nat.cast_sub hf3_pos, Nat.cast_one]
      constructor
      · linarith [pow_pos hinv_pos (m + 2)]
      · linarith [pow_pos hinv_pos (m + 2)]
    have hfl2 : ⌊((Nat.fib (m + 2) : ℝ) + 1) * Real.goldenRatio⌋₊ = Nat.fib (m + 3) + 1 := by
      rw [add_mul, one_mul, hfib, hpsi_pow]
      apply Nat.floor_eq_iff (by linarith [pow_pos hinv_pos (m + 2), phi_pos]) |>.mpr
      push_cast
      constructor
      · linarith [pow_pos hinv_pos (m + 2)]
      · linarith [pow_pos hinv_pos (m + 2), phi_lt_two]
    rw [hfl1, hfl2, Nat.cast_add, Nat.cast_sub hf3_pos]
    push_cast
    ring
  · have hm_odd : Odd (m + 2) := by
      rw [Nat.odd_iff]; omega
    have hm1 : 1 ≤ m := by omega
    have hpsi_pow : Real.goldenConj ^ (m + 2) = -(Real.goldenRatio⁻¹ ^ (m + 2)) := by
      rw [psi_eq_neg_inv, hm_odd.neg_pow]
    have hpow_le3 : Real.goldenRatio⁻¹ ^ (m + 2) ≤ Real.goldenRatio⁻¹ ^ 3 :=
      pow_le_pow_of_le_one (le_of_lt hinv_pos) (le_of_lt inv_phi_lt_one) (by omega)
    have hinv_cube := inv_phi_cube
    have h3phi : 3 * Real.goldenRatio < 5 := by
      rw [Real.goldenRatio]
      have h5 : Real.sqrt 5 < 7 / 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    have hfl1 : ⌊(Nat.fib (m + 2) : ℝ) * Real.goldenRatio⌋₊ = Nat.fib (m + 3) := by
      rw [hfib, hpsi_pow, sub_neg_eq_add]
      apply Nat.floor_eq_iff (by positivity) |>.mpr
      constructor
      · linarith [pow_pos hinv_pos (m + 2)]
      · linarith [pow_pos hinv_pos (m + 2)]
    have hfl2 : ⌊((Nat.fib (m + 2) : ℝ) + 1) * Real.goldenRatio⌋₊ = Nat.fib (m + 3) + 1 := by
      rw [add_mul, one_mul, hfib, hpsi_pow, sub_neg_eq_add]
      apply Nat.floor_eq_iff (by positivity) |>.mpr
      push_cast
      constructor
      · linarith [pow_pos hinv_pos (m + 2), phi_gt_one]
      · linarith
    rw [hfl1, hfl2, Nat.cast_add]
    push_cast
    ring

private lemma d_shift (m r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < Nat.fib (m + 1)) :
    d (r + Nat.fib (m + 2)) = d r := by
  have hm : 1 ≤ m := by
    by_contra h
    push Not at h
    have : m = 0 := by omega
    subst this
    simp at hr2
    omega
  rw [d, d]
  have h1 := floor_shift m r hm hr1 (by omega)
  have h2 := floor_shift m (r + 1) hm (by omega) (by omega)
  have heq1 : ((r + Nat.fib (m + 2) : ℕ) : ℝ) + 1 = (((r + 1) + Nat.fib (m + 2) : ℕ) : ℝ) := by
    push_cast; ring
  have heq2 : ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [heq1, h2, h1, heq2]
  push_cast
  ring

/-! ### Part 2: Algebraic reduction of `num * den⁻¹` -/

private lemma const_den : constantCoeff den = 1 := by
  simp only [den, constantCoeff_mk, Nat.cast_zero, zero_add, one_mul, floor_phi]
  norm_num

private lemma coeff_num_sub_den (n : ℕ) : coeff n (num - den) = (n : ℚ) + 1 := by
  rw [map_sub, num, den, coeff_mk, coeff_mk]
  have hsq : ((n : ℝ) + 1) * Real.goldenRatio ^ 2 =
      ((n : ℝ) + 1) * Real.goldenRatio + ((n + 1 : ℕ) : ℝ) := by
    rw [phi_sq]; push_cast; ring
  rw [hsq, Nat.floor_add_natCast (by positivity)]
  push_cast
  ring

private lemma omx_sq_mul_num_sub_den : omx ^ 2 * (num - den) = 1 := by
  have h1 : ∀ n, coeff n (omx * (num - den)) = 1 := by
    intro n
    rw [coeff_omx_mul]
    split_ifs with hn
    · subst hn; rw [coeff_num_sub_den]; norm_num
    · rw [coeff_num_sub_den, coeff_num_sub_den]
      have : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [this]; ring
  ext n
  rw [sq, mul_assoc, coeff_omx_mul]
  cases n with
  | zero => simp [h1 0]
  | succ k => simp [h1 (k + 1), h1 k]

private lemma const_omx : constantCoeff omx = 1 := by
  simp [omx]

private lemma const_omx_sq_den : constantCoeff (omx ^ 2 * den) = 1 := by
  simp [const_omx, const_den]

private lemma num_mul_den_inv : num * den⁻¹ = 1 + (omx ^ 2 * den)⁻¹ := by
  have hden := inv_mul_eq_one_of_const_eq_one const_den
  have hnum : num = den + (num - den) := by ring
  rw [hnum, add_mul, hden]
  congr 1
  apply eq_inv_of_mul_eq_one const_omx_sq_den
  calc (num - den) * den⁻¹ * (omx ^ 2 * den)
      = (omx ^ 2 * (num - den)) * (den * den⁻¹) := by ring
    _ = 1 := by rw [omx_sq_mul_num_sub_den, hden, mul_one]

private lemma coeff_omx_mul_den (n : ℕ) : coeff n (omx * den) = d n := by
  rw [coeff_omx_mul]
  cases n with
  | zero =>
    simp only [↓reduceIte, den, coeff_mk, Nat.cast_zero, zero_add, one_mul, floor_phi, d_zero]
    norm_num
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, den, coeff_mk, d]
    push_cast
    ring_nf

/-! ### Part 3: Convergents `P m`, `Q m` and their closed forms -/

private noncomputable def P : ℕ → PowerSeries ℚ
  | 0 => 1
  | 1 => 1 + PowerSeries.X
  | m + 2 => P (m + 1) + PowerSeries.X ^ (Nat.fib (m + 2)) * P m

private noncomputable def Q : ℕ → PowerSeries ℚ
  | 0 => 1
  | 1 => 1
  | m + 2 => Q (m + 1) + PowerSeries.X ^ (Nat.fib (m + 2)) * Q m

private lemma const_Q (m : ℕ) : constantCoeff (Q m) = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Q]
    | 1 => simp [Q]
    | k + 2 =>
      rw [Q, map_add, map_mul, map_pow, constantCoeff_X, zero_pow (Nat.ne_of_gt (Nat.fib_pos.mpr (by omega)))]
      simp [ih (k + 1) (by omega)]

private lemma omx_mul_Q (m : ℕ) : omx * Q m = 1 - PowerSeries.X ^ (Nat.fib (m + 1)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Q, omx]
    | 1 => simp [Q, omx, Nat.fib_two]
    | k + 2 =>
      rw [Q, mul_add, ih (k + 1) (by omega)]
      have hcomm : omx * (PowerSeries.X ^ Nat.fib (k + 2) * Q k) =
          PowerSeries.X ^ Nat.fib (k + 2) * (omx * Q k) := by ring
      rw [hcomm, ih k (by omega), mul_sub, mul_one, ← pow_add]
      have hf : Nat.fib (k + 2) + Nat.fib (k + 1) = Nat.fib (k + 3) := by
        rw [add_comm]; exact Nat.fib_add_two.symm
      rw [hf]
      ring

private noncomputable def S : ℕ → ℕ → PowerSeries ℚ → PowerSeries ℚ
  | 0, _, y => y
  | m + 1, k, y => 1 + PowerSeries.X ^ (Nat.fib k) * (S m (k + 1) y)⁻¹

private lemma S_one_eq_T (m k : ℕ) : S m k 1 = T m k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [S, T, ih]

private lemma S_succ_step (m k : ℕ) (y : PowerSeries ℚ) :
    S (m + 1) k y = S m k (1 + PowerSeries.X ^ (Nat.fib (k + m)) * y⁻¹) := by
  induction m generalizing k with
  | zero => simp [S]
  | succ m ih =>
    change 1 + PowerSeries.X ^ Nat.fib k * (S (m + 1) (k + 1) y)⁻¹ =
      1 + PowerSeries.X ^ Nat.fib k *
        (S m (k + 1) (1 + PowerSeries.X ^ Nat.fib (k + (m + 1)) * y⁻¹))⁻¹
    rw [ih (k + 1)]
    congr 3
    ring_nf

private lemma const_T (m k : ℕ) (hk : 1 ≤ k) : constantCoeff (T m k) = 1 := by
  cases m with
  | zero => simp [T]
  | succ m =>
    rw [T, map_add, map_one, map_mul, map_pow, constantCoeff_X,
      zero_pow (Nat.ne_of_gt (Nat.fib_pos.mpr (by omega)))]
    simp

private lemma S_eq_homography (m : ℕ) (y : PowerSeries ℚ) (hy : constantCoeff y = 1) :
    S (m + 2) 1 y =
      (P (m + 1) * y + PowerSeries.X ^ (Nat.fib (m + 2)) * P m) *
      (Q (m + 1) * y + PowerSeries.X ^ (Nat.fib (m + 2)) * Q m)⁻¹ := by
  induction m generalizing y with
  | zero =>
    have hy1 := inv_mul_eq_one_of_const_eq_one hy
    have hden_const : constantCoeff (1 + PowerSeries.X * y⁻¹) = 1 := by
      simp [constantCoeff_X]
    have hden1 := inv_mul_eq_one_of_const_eq_one hden_const
    have hq_const : constantCoeff (Q 1 * y + PowerSeries.X ^ Nat.fib 2 * Q 0) = 1 := by
      simp [Q, Nat.fib_two, hy, constantCoeff_X]
    have hS : S 2 1 y = 1 + PowerSeries.X * (1 + PowerSeries.X * y⁻¹)⁻¹ := by
      simp [S, Nat.fib_one, Nat.fib_two]
    rw [hS]
    have hmul : (1 + PowerSeries.X * (1 + PowerSeries.X * y⁻¹)⁻¹) *
        (Q 1 * y + PowerSeries.X ^ Nat.fib 2 * Q 0) =
        P 1 * y + PowerSeries.X ^ Nat.fib 2 * P 0 := by
      simp only [P, Q, Nat.fib_two, pow_one, one_mul, mul_one]
      have hfactor : y + PowerSeries.X = (1 + PowerSeries.X * y⁻¹) * y := by
        rw [add_mul, one_mul, mul_assoc, mul_comm y⁻¹, hy1, mul_one]
      calc (1 + PowerSeries.X * (1 + PowerSeries.X * y⁻¹)⁻¹) * (y + PowerSeries.X)
          = (y + PowerSeries.X) + PowerSeries.X * (1 + PowerSeries.X * y⁻¹)⁻¹ * ((1 + PowerSeries.X * y⁻¹) * y) := by
              rw [hfactor]; ring
        _ = (y + PowerSeries.X) + PowerSeries.X * y := by
              linear_combination PowerSeries.X * y * hden1
        _ = (1 + PowerSeries.X) * y + PowerSeries.X := by ring
    calc 1 + PowerSeries.X * (1 + PowerSeries.X * y⁻¹)⁻¹
        = (1 + PowerSeries.X * (1 + PowerSeries.X * y⁻¹)⁻¹) * 1 := (mul_one _).symm
      _ = (1 + PowerSeries.X * (1 + PowerSeries.X * y⁻¹)⁻¹) *
          ((Q 1 * y + PowerSeries.X ^ Nat.fib 2 * Q 0) *
           (Q 1 * y + PowerSeries.X ^ Nat.fib 2 * Q 0)⁻¹) := by
          rw [inv_mul_eq_one_of_const_eq_one hq_const]
      _ = ((1 + PowerSeries.X * (1 + PowerSeries.X * y⁻¹)⁻¹) *
           (Q 1 * y + PowerSeries.X ^ Nat.fib 2 * Q 0)) *
           (Q 1 * y + PowerSeries.X ^ Nat.fib 2 * Q 0)⁻¹ := by ring
      _ = _ := by rw [hmul]
  | succ m ih =>
    rw [S_succ_step]
    have hidx : 1 + (m + 2) = m + 3 := by omega
    rw [hidx]
    have hf2 : Nat.fib (m + 2) ≠ 0 := Nat.ne_of_gt (Nat.fib_pos.mpr (by omega))
    have hf3 : Nat.fib (m + 3) ≠ 0 := Nat.ne_of_gt (Nat.fib_pos.mpr (by omega))
    set y' := 1 + PowerSeries.X ^ (Nat.fib (m + 3)) * y⁻¹
    have hy' : constantCoeff y' = 1 := by
      simp [y', constantCoeff_X, zero_pow hf3]
    rw [ih y' hy']
    have hy1 := inv_mul_eq_one_of_const_eq_one hy
    have hy'_mul : y' * y = y + PowerSeries.X ^ (Nat.fib (m + 3)) := by
      simp only [y']
      calc (1 + PowerSeries.X ^ Nat.fib (m + 3) * y⁻¹) * y
          = y + PowerSeries.X ^ Nat.fib (m + 3) * (y * y⁻¹) := by ring
        _ = y + PowerSeries.X ^ Nat.fib (m + 3) := by rw [hy1, mul_one]
    have hnum : (P (m + 1) * y' + PowerSeries.X ^ Nat.fib (m + 2) * P m) * y =
        P (m + 2) * y + PowerSeries.X ^ Nat.fib (m + 3) * P (m + 1) := by
      rw [add_mul, mul_assoc, hy'_mul, P]
      ring
    have hden : (Q (m + 1) * y' + PowerSeries.X ^ Nat.fib (m + 2) * Q m) * y =
        Q (m + 2) * y + PowerSeries.X ^ Nat.fib (m + 3) * Q (m + 1) := by
      rw [add_mul, mul_assoc, hy'_mul, Q]
      ring
    have hc1 : constantCoeff (Q (m + 1) * y' + PowerSeries.X ^ Nat.fib (m + 2) * Q m) = 1 := by
      simp [const_Q, hy', constantCoeff_X, zero_pow hf2]
    have hc2 : constantCoeff (Q (m + 2) * y + PowerSeries.X ^ Nat.fib (m + 3) * Q (m + 1)) = 1 := by
      simp [const_Q, hy, constantCoeff_X, zero_pow hf3]
    have hinv_rel : (Q (m + 1) * y' + PowerSeries.X ^ Nat.fib (m + 2) * Q m)⁻¹ =
        y * (Q (m + 2) * y + PowerSeries.X ^ Nat.fib (m + 3) * Q (m + 1))⁻¹ := by
      symm
      apply eq_inv_of_mul_eq_one hc1
      calc y * (Q (m + 2) * y + PowerSeries.X ^ Nat.fib (m + 3) * Q (m + 1))⁻¹ *
            (Q (m + 1) * y' + PowerSeries.X ^ Nat.fib (m + 2) * Q m)
          = ((Q (m + 1) * y' + PowerSeries.X ^ Nat.fib (m + 2) * Q m) * y) *
            (Q (m + 2) * y + PowerSeries.X ^ Nat.fib (m + 3) * Q (m + 1))⁻¹ := by ring
        _ = 1 := by rw [hden, inv_mul_eq_one_of_const_eq_one hc2]
    rw [hinv_rel, ← mul_assoc, hnum]

private lemma T_eq_P_mul_Q_inv (m : ℕ) : T m 1 = P m * (Q m)⁻¹ := by
  match m with
  | 0 => simp [T, P, Q]
  | 1 => simp [T, P, Q, Nat.fib_one]
  | k + 2 =>
    rw [← S_one_eq_T, S_eq_homography k 1 (by simp)]
    simp only [mul_one, P, Q]

private lemma T_mul_Q (m : ℕ) : T m 1 * Q m = P m := by
  rw [T_eq_P_mul_Q_inv, mul_assoc, mul_comm (Q m)⁻¹, inv_mul_eq_one_of_const_eq_one (const_Q m), mul_one]

/-! ### Part 4: Exact coefficients of `P m` and main theorem -/

private lemma coeff_P (m n : ℕ) :
    coeff n (P m) =
      if n < Nat.fib (m + 1) then d n
      else if m % 2 = 1 ∧ n = Nat.fib (m + 1) then 1
      else 0 := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    match m with
    | 0 =>
      simp only [P, Nat.zero_mod, zero_ne_one, false_and, ↓reduceIte]
      cases n with
      | zero => simp [d_zero]
      | succ k => simp
    | 1 =>
      simp only [P, Nat.one_mod, true_and, map_add, coeff_one, coeff_X]
      cases n with
      | zero => simp [d_zero]
      | succ k =>
        cases k with
        | zero => simp
        | succ l => simp
    | k + 2 =>
      rw [P, map_add]
      have ih1 := ih (k + 1) (by omega) n
      have hfib_sum : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have hf1_pos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
      have hshift : coeff n (PowerSeries.X ^ Nat.fib (k + 2) * P k) =
          if Nat.fib (k + 2) ≤ n then coeff (n - Nat.fib (k + 2)) (P k) else 0 := by
        split_ifs with hle
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hle
          rw [Nat.add_sub_cancel, mul_comm, PowerSeries.coeff_mul_X_pow']
          simp
        · push Not at hle
          rw [mul_comm, PowerSeries.coeff_mul_X_pow']
          simp [Nat.not_le.mpr hle]
      rw [ih1, hshift]
      by_cases h1 : n < Nat.fib (k + 2)
      · have hnotle : ¬ Nat.fib (k + 2) ≤ n := by omega
        have hlt3 : n < Nat.fib (k + 3) := by omega
        simp [h1, hnotle, hlt3]
      · by_cases h2 : n = Nat.fib (k + 2)
        · subst h2
          have hlt3 : Nat.fib (k + 2) < Nat.fib (k + 3) := by omega
          have h0 : coeff 0 (P k) = d 0 := by
            rw [ih k (by omega) 0]
            simp [show 0 < Nat.fib (k + 1) by omega]
          simp only [lt_self_iff_false, ↓reduceIte, le_refl, Nat.sub_self, h0, d_zero, hlt3, d_fib]
          by_cases he : k % 2 = 0
          · have : (k + 1) % 2 = 1 := by omega
            simp [he, this]; norm_num
          · have : (k + 1) % 2 = 0 := by omega
            simp [he, this]
        · by_cases h3 : n < Nat.fib (k + 3)
          · have hle : Nat.fib (k + 2) ≤ n := by omega
            have hnot1 : ¬ n < Nat.fib (k + 2) := by omega
            have hnot2 : ¬ n = Nat.fib (k + 2) := h2
            set r := n - Nat.fib (k + 2)
            have hr1 : 1 ≤ r := by omega
            have hr2 : r < Nat.fib (k + 1) := by omega
            have ihr : coeff r (P k) = d r := by
              rw [ih k (by omega) r]
              simp [hr2]
            have hn_eq : n = r + Nat.fib (k + 2) := by omega
            simp only [hnot1, hnot2, and_false, ↓reduceIte, hle, zero_add, h3]
            rw [ihr, hn_eq, d_shift k r hr1 hr2]
          · by_cases h4 : n = Nat.fib (k + 3)
            · subst h4
              have hle : Nat.fib (k + 2) ≤ Nat.fib (k + 3) := by omega
              have hnot1 : ¬ Nat.fib (k + 3) < Nat.fib (k + 2) := by omega
              have hnot2 : ¬ Nat.fib (k + 3) = Nat.fib (k + 2) := by omega
              have hsub : Nat.fib (k + 3) - Nat.fib (k + 2) = Nat.fib (k + 1) := by omega
              have ihr := ih k (by omega) (Nat.fib (k + 1))
              simp only [lt_self_iff_false, ↓reduceIte, and_true] at ihr
              simp only [hnot1, hnot2, and_false, ↓reduceIte, hle, zero_add, hsub, ihr,
                lt_self_iff_false, and_true]
              have hmod : (k + 2) % 2 = k % 2 := by omega
              rw [hmod]
            · have hle : Nat.fib (k + 2) ≤ n := by omega
              have hnot1 : ¬ n < Nat.fib (k + 2) := by omega
              have hnot2 : ¬ n = Nat.fib (k + 2) := h2
              have hsub_gt : Nat.fib (k + 1) < n - Nat.fib (k + 2) := by omega
              have ihr := ih k (by omega) (n - Nat.fib (k + 2))
              have hnot_lt : ¬ n - Nat.fib (k + 2) < Nat.fib (k + 1) := by omega
              have hnot_eq : ¬ n - Nat.fib (k + 2) = Nat.fib (k + 1) := by omega
              simp only [hnot_lt, hnot_eq, and_false, ↓reduceIte] at ihr
              simp [hnot1, hnot2, hle, h3, h4, ihr]

private lemma coeff_T_eq (m k : ℕ) (hk : k < Nat.fib (m + 1)) :
    coeff k (T m 1) = coeff k (omx ^ 2 * den) := by
  have h1 : T m 1 * (1 - PowerSeries.X ^ (Nat.fib (m + 1))) = omx * P m := by
    calc T m 1 * (1 - PowerSeries.X ^ (Nat.fib (m + 1)))
        = T m 1 * (omx * Q m) := by rw [omx_mul_Q]
      _ = omx * (T m 1 * Q m) := by ring
      _ = omx * P m := by rw [T_mul_Q]
  have hdiff : T m 1 - omx ^ 2 * den =
      T m 1 * PowerSeries.X ^ (Nat.fib (m + 1)) + omx * (P m - omx * den) := by
    linear_combination h1
  have hzero : coeff k (T m 1 - omx ^ 2 * den) = 0 := by
    rw [hdiff, map_add]
    have ha : coeff k (T m 1 * PowerSeries.X ^ (Nat.fib (m + 1))) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow']
      simp [Nat.not_le.mpr hk]
    have hb : coeff k (omx * (P m - omx * den)) = 0 := by
      rw [mul_comm]
      apply coeff_mul_eq_zero_of_lt (n := k) _ k le_rfl
      intro j hj
      rw [map_sub, coeff_P, coeff_omx_mul_den]
      have hjlt : j < Nat.fib (m + 1) := lt_of_le_of_lt hj hk
      simp [hjlt]
    rw [ha, hb, add_zero]
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

private lemma lt_fib_add_two (n : ℕ) : n < Nat.fib (n + 2) := by
  induction n with
  | zero => simp [Nat.fib_two]
  | succ k ih =>
    have hf : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hpos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    omega

theorem main_proof : ∀ n : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    coeff n (1 + (T N 1)⁻¹) = coeff n (num * den⁻¹) := by
  intro n
  refine ⟨n + 1, fun N hN => ?_⟩
  rw [num_mul_den_inv, map_add, map_add]
  congr 1
  apply coeff_inv_eq_of_eq_le (const_T N 1 le_rfl) const_omx_sq_den
  intro k hk
  apply coeff_T_eq
  have h1 : n < Nat.fib (n + 2) := lt_fib_add_two n
  have h2 : Nat.fib (n + 2) ≤ Nat.fib (N + 1) := Nat.fib_mono (by omega)
  omega

end OMA.A279586Proof

open OMA.A279586Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a279586.main :=
  main_proof
