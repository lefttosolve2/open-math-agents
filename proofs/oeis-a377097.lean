import OMAStatements.S_oeis_a377097
import Mathlib

/-!
# Disproof of OEIS A377097 Formula (3)

At n = 1, the defining conditions of A(x) with a(0) = a(1) = 1 force
[x^2] A(x) = -1 and [x^3] A(x) = -7, giving [x^3] A(x)^7 = -56,
whereas formula (3) asserts [x^3] A(x)^7 = 8 * 7 = 56.
-/

open PowerSeries

private lemma coeff_zero_mul (f g : PowerSeries ℚ) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_mul]

private lemma coeff_one_mul (f g : PowerSeries ℚ) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

private lemma coeff_two_mul (f g : PowerSeries ℚ) :
    coeff 2 (f * g) =
      coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp
  ring

private lemma coeff_three_mul (f g : PowerSeries ℚ) :
    coeff 3 (f * g) =
      coeff 0 f * coeff 3 g + coeff 1 f * coeff 2 g +
        coeff 2 f * coeff 1 g + coeff 3 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ]
  simp
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377097.main) := by
  rintro ⟨A, h0, h1, heven, hodd, hform⟩
  have hc0 : coeff 0 A = 1 := by simpa [coeff_zero_eq_constantCoeff] using h0
  have hpow0 : ∀ k : ℕ, coeff 0 (A ^ k) = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, coeff_zero_mul, ih, hc0, mul_one]
  have hpow1 : ∀ k : ℕ, coeff 1 (A ^ k) = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, coeff_one_mul, hpow0, h1, ih, hc0]
      push_cast
      ring
  have hpow2 : ∀ k : ℕ, coeff 2 (A ^ k) =
      (k : ℚ) * coeff 2 A + (k : ℚ) * ((k : ℚ) - 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, coeff_two_mul, hpow0, hpow1, ih, hc0, h1]
      push_cast
      ring
  have hpow3 : ∀ k : ℕ, coeff 3 (A ^ k) =
      (k : ℚ) * coeff 3 A + (k : ℚ) * ((k : ℚ) - 1) * coeff 2 A +
        (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, coeff_three_mul, hpow0, hpow1, hpow2, ih, hc0, h1]
      push_cast
      ring
  have h2 : coeff 2 (A ^ 5) = 5 := by simpa using heven 1 le_rfl
  have h3eq : coeff 3 (A ^ 7) = coeff 3 (A ^ 8) := by simpa using hodd 1 le_rfl
  have h3val : coeff 3 (A ^ 7) = 56 := by
    have h := hform 1 le_rfl
    norm_num [Finset.Icc_self] at h
    exact h
  rw [hpow2 5] at h2
  rw [hpow3 7, hpow3 8] at h3eq
  rw [hpow3 7] at h3val
  norm_num at h2 h3eq h3val
  linarith
