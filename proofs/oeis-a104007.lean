import OMAStatements.S_oeis_a104007
import Mathlib

/-!
# Proof of OEIS A104007

We prove that for all `n : ℕ`, the denominator of `[x^(2n+1)] u⁻¹ ^ 2` equals the denominator of
`zetaRatio n`, where `u(x) = (1 - exp(-2x)) / x`.

1. Using `sum_bernoulli`, we show that `g(x) = ∑ m, B_m (-2)^m / (2 m!) x^m` satisfies `u * g = 1`,
   so `u⁻¹ = g`.
2. Differentiating `u` term-by-term yields `u + X * u' = 2 - 2 * X * u`. Multiplying by `g ^ 2` and
   using `u * g = 1` and `u' * g + u * g' = 0` gives `2 * g ^ 2 = 2 * X * g + g - X * g'`.
3. Taking the `(2n + 1)`-th coefficient gives `coeff (2n + 1) (g ^ 2) = coeff (2n) g - n * coeff (2n + 1) g`.
   For `n = 0` this equals `1 / 2 = -zetaRatio 0`; for `n ≥ 1`, `bernoulli (2n + 1) = 0`, so it
   equals `coeff (2n) g = (-1)^(n - 1) * zetaRatio n`. In both cases the rational denominators match.
-/

namespace OMA.A104007Proof

open OMA.S_oeis_a104007 PowerSeries

/-- Explicit power series inverse of `u`, given by Bernoulli numbers. -/
noncomputable def g : PowerSeries ℚ :=
  PowerSeries.mk fun m => bernoulli m * (-2 : ℚ) ^ m / (2 * (m.factorial : ℚ))

private lemma u_mul_g : u * g = 1 := by
  rw [mul_comm]
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      coeff k g * coeff (n - k) u =
        ((-2 : ℚ) ^ n / ((n + 1).factorial : ℚ)) * (((n + 1).choose k : ℚ) * bernoulli k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [u, g, coeff_mk]
    have hsub : n + 1 - k = n - k + 1 := by omega
    have hch : ((n + 1).choose k : ℚ) * (k.factorial : ℚ) * ((n - k + 1).factorial : ℚ) =
        ((n + 1).factorial : ℚ) := by
      rw [← hsub]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1)
    have hfac1 : ((n - k + 1).factorial : ℚ) ≠ 0 := by positivity
    have hfac2 : (k.factorial : ℚ) ≠ 0 := by positivity
    have hfac3 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    have hpow : (-2 : ℚ) ^ k * (-2 : ℚ) ^ (n - k + 1) = (-2 : ℚ) ^ n * (-2 : ℚ) := by
      rw [← pow_add, show k + (n - k + 1) = n + 1 by omega, pow_succ]
    field_simp
    linear_combination -((-2 : ℚ) ^ n * bernoulli k * 2) * hch
      - (bernoulli k * ((n + 1).factorial : ℚ)) * hpow
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bernoulli (n + 1)]
  cases n with
  | zero => simp
  | succ m => simp

private lemma u_inv_eq_g : u⁻¹ = g := by
  have hu : constantCoeff u ≠ 0 := by simp [u]
  have hinv : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u hu
  calc u⁻¹ = 1 * u⁻¹ := (one_mul _).symm
    _ = (g * u) * u⁻¹ := by rw [mul_comm g u, u_mul_g]
    _ = g * (u * u⁻¹) := mul_assoc _ _ _
    _ = g := by rw [hinv, mul_one]

private lemma u_diff_eq : u + X * derivative ℚ u = 2 - 2 * X * u := by
  ext n
  cases n with
  | zero =>
    rw [show (2 : PowerSeries ℚ) = C 2 from rfl]
    simp [u]
  | succ m =>
    rw [show (2 : PowerSeries ℚ) = C 2 from rfl,
      show C 2 * X * u = C 2 * (X * u) from mul_assoc _ _ _,
      map_add, map_sub, coeff_succ_X_mul, coeff_derivative, coeff_succ_C,
      coeff_C_mul, coeff_succ_X_mul, zero_sub]
    simp only [u, coeff_mk]
    have hfac : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    have hfac' : ((m + 2).factorial : ℚ) = (m + 2 : ℚ) * ((m + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac'' : ((m + 2).factorial : ℚ) ≠ 0 := by positivity
    rw [show m + 1 + 1 = m + 2 by omega]
    field_simp
    rw [hfac', pow_succ]
    ring

private lemma two_mul_g_sq : 2 * g ^ 2 = 2 * X * g + g - X * derivative ℚ g := by
  have hder : derivative ℚ u * g + u * derivative ℚ g = 0 := by
    have h := congrArg (derivative ℚ) u_mul_g
    rw [(derivative ℚ).leibniz u g, (derivative ℚ).map_one_eq_zero] at h
    simpa [smul_eq_mul, add_comm, mul_comm] using h
  have hmul := congrArg (fun p : PowerSeries ℚ => g ^ 2 * p) u_diff_eq
  have h1 : g ^ 2 * (u + X * derivative ℚ u) = g - X * derivative ℚ g := by
    linear_combination g * u_mul_g + X * g * hder - X * derivative ℚ g * u_mul_g
  have h2 : g ^ 2 * (2 - 2 * X * u) = 2 * g ^ 2 - 2 * X * g := by
    linear_combination -2 * X * g * u_mul_g
  linear_combination h2.symm.trans (hmul.symm.trans h1)

private lemma coeff_g_sq_odd (n : ℕ) :
    coeff (2 * n + 1) (g ^ 2) = coeff (2 * n) g - (n : ℚ) * coeff (2 * n + 1) g := by
  have h2 : coeff (2 * n + 1) (2 * g ^ 2) = 2 * coeff (2 * n + 1) (g ^ 2) := by
    rw [show (2 : PowerSeries ℚ) * g ^ 2 = C 2 * g ^ 2 from rfl, coeff_C_mul]
  have h2X : coeff (2 * n + 1) (2 * X * g) = 2 * coeff (2 * n) g := by
    rw [show (2 : PowerSeries ℚ) * X * g = C 2 * (X * g) from by
      rw [show (2 : PowerSeries ℚ) = C 2 from rfl, mul_assoc], coeff_C_mul, coeff_succ_X_mul]
  have hXd : coeff (2 * n + 1) (X * derivative ℚ g) = (2 * n + 1 : ℚ) * coeff (2 * n + 1) g := by
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring
  have h' := congrArg (coeff (2 * n + 1)) two_mul_g_sq
  rw [h2, map_sub, map_add, h2X, hXd] at h'
  linarith

private lemma den_neg_one_pow_mul (k : ℕ) (q : ℚ) : ((-1 : ℚ) ^ k * q).den = q.den := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, one_mul]
  · rw [hk.neg_one_pow, neg_one_mul, Rat.neg_den]

private lemma main_proof : ∀ n : ℕ, a (2 * n + 1) = A002432 n := by
  intro n
  unfold a A002432
  rw [u_inv_eq_g, coeff_g_sq_odd]
  cases n with
  | zero =>
    simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, sub_zero, zetaRatio, ↓reduceIte]
    simp only [g, coeff_mk, bernoulli_zero, pow_zero, Nat.factorial_zero, Nat.cast_one]
    norm_num
  | succ m =>
    have hodd : Odd (2 * (m + 1) + 1) := ⟨m + 1, by ring⟩
    have hb : bernoulli (2 * (m + 1) + 1) = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
    have hcg : coeff (2 * (m + 1) + 1) g = 0 := by
      simp [g, hb]
    rw [hcg, mul_zero, sub_zero]
    have hcoeff : coeff (2 * (m + 1)) g = (-1 : ℚ) ^ m * zetaRatio (m + 1) := by
      simp only [g, coeff_mk, zetaRatio, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hpow : (-2 : ℚ) ^ (2 * (m + 1)) = 2 * (2 : ℚ) ^ (2 * (m + 1) - 1) := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
        have heven : (-2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ (2 * m) := by
          rw [pow_mul, pow_mul]
          norm_num
        rw [show 2 * m + 2 = 2 * m + 1 + 1 by omega, pow_succ, pow_succ, heven]
        ring
      have hneg : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
        rw [← mul_pow]
        norm_num
      rw [hpow]
      have hfac : ((2 * (m + 1)).factorial : ℚ) ≠ 0 := by positivity
      field_simp
      rw [sq, hneg, mul_one]
    rw [hcoeff, den_neg_one_pow_mul]

end OMA.A104007Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a104007.main :=
  OMA.A104007Proof.main_proof
