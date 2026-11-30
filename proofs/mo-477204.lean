import OMAStatements.S_mo_477204
import Mathlib

/-!
MathOverflow question 477204 (https://mathoverflow.net/questions/477204): the Dirichlet series
of the denominators in A375568 has a half-plane of absolute convergence.

Proof: a crude polynomial bound. For `n ≥ 1` the divisor `weightedSum n` is `S / n` with `S` an
integer double sum of `n ^ 2` values of the Dirichlet inverse of the totient, each evaluated at a
gcd `g ≤ n`, hence of absolute value at most `g ^ 2 ≤ n ^ 2`; so `|S| ≤ n ^ 4`. When `S ≠ 0` the
quotient `etaCoeff n / (S / n) = (etaCoeff n * n) / S` has denominator dividing `S`, so the
denominator is at most `n ^ 4`; when `S = 0` it is `1` by convention. The series therefore
converges absolutely for `Re s > 5`.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P477204

open OMA.S_mo_477204

theorem totientInverse_abs_le (k : ℕ) : |totientInverse k| ≤ (k : ℤ) ^ 2 := by
  unfold totientInverse
  calc |∑ d ∈ k.divisors, ArithmeticFunction.moebius d * (d : ℤ)|
      ≤ ∑ d ∈ k.divisors, |ArithmeticFunction.moebius d * (d : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ k.divisors, (k : ℤ) := Finset.sum_le_sum (fun d hd => by
        rw [abs_mul]
        have h1 : |ArithmeticFunction.moebius d| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        have h2 : |(d : ℤ)| ≤ k := by
          rw [Nat.abs_cast]; exact_mod_cast Nat.divisor_le hd
        calc |ArithmeticFunction.moebius d| * |(d : ℤ)| ≤ 1 * (k : ℤ) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
          _ = k := one_mul _)
    _ = (k.divisors.card : ℤ) * (k : ℤ) := by simp
    _ ≤ (k : ℤ) * k := by
        gcongr
        exact_mod_cast Nat.card_divisors_le_self k
    _ = (k : ℤ) ^ 2 := by ring

/-- The integer numerator of `weightedSum`. -/
def S (n : ℕ) : ℤ :=
  ∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
    totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ))

theorem weightedSum_eq (n : ℕ) : weightedSum n = (S n : ℚ) / n := by
  unfold weightedSum S
  push_cast
  rfl

theorem term_abs_le (n : ℕ) (hn : n ≠ 0) (a : ℤ) :
    |totientInverse (Int.gcd a (n : ℤ))| ≤ (n : ℤ) ^ 2 := by
  have hg : Int.gcd a (n : ℤ) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a (n : ℤ)))
  have hg' : ((Int.gcd a (n : ℤ) : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hg
  calc |totientInverse (Int.gcd a (n : ℤ))| ≤ ((Int.gcd a (n : ℤ) : ℕ) : ℤ) ^ 2 :=
        totientInverse_abs_le _
    _ ≤ (n : ℤ) ^ 2 := by gcongr

theorem S_abs_le (n : ℕ) (hn : n ≠ 0) : |S n| ≤ (n : ℤ) ^ 4 := by
  unfold S
  calc |∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
          totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ))|
      ≤ ∑ y ∈ Finset.Icc 1 n, |∑ x ∈ Finset.Icc 1 n,
          totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n, (n : ℤ) ^ 2 :=
        Finset.sum_le_sum (fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun x _ => term_abs_le n hn _)))
    _ = (n : ℤ) ^ 4 := by
        simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, nsmul_eq_mul]
        push_cast
        ring

theorem denominator_le (n : ℕ) (hn : n ≠ 0) : denominator n ≤ n ^ 4 := by
  unfold denominator
  split_ifs with h
  · exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hn)
  · have hw := weightedSum_eq n
    have hS : S n ≠ 0 := by
      intro h0
      apply h
      rw [hw, h0]
      simp
    have hSq : (S n : ℚ) ≠ 0 := by exact_mod_cast hS
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have e : (etaCoeff n : ℚ) / weightedSum n
        = ((etaCoeff n * (n : ℤ) : ℤ) : ℚ) / ((S n : ℤ) : ℚ) := by
      rw [hw]
      push_cast
      field_simp
    rw [e]
    have hd := Rat.den_dvd (etaCoeff n * (n : ℤ)) (S n)
    have h1 := Int.le_of_dvd (abs_pos.mpr hS) ((dvd_abs _ _).mpr hd)
    have h2 := h1.trans (S_abs_le n hn)
    exact_mod_cast h2

end OMA.P477204

theorem OMA.solution : type_of% @OMA.S_mo_477204.main := by
  refine ⟨5, fun s hs => LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n hn => ?_⟩⟩
  rw [one_mul, Complex.norm_natCast]
  have h4 : ((5 : ℝ) - 1) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_natCast]
  exact_mod_cast OMA.P477204.denominator_le n hn
