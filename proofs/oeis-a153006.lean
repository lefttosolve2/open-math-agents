import OMAStatements.S_oeis_a153006
import Mathlib

/-!
OEIS A153006. Write `N = 2 ^ (j + 1) - 1`. Every factor with index above `j` is `1` plus a multiple
of `X ^ N`, so the coefficient of `X ^ N` only sees the first `j` factors, whose product `Q` is a
polynomial of degree at most `N - 1` with value `4 ^ j` at `1` and coefficient `2 ^ j` in degree
`N - 1`. The coefficient of `X ^ (N - 1)` in `(1 + 2 X + 2 X ^ 2 + ...) * Q` is twice the sum of all
coefficients of `Q` minus the top one, that is `2 * 4 ^ j - 2 ^ j = 2 ^ j * (2 ^ (j + 1) - 1)`.
For a Mersenne prime this is the even perfect number of Euclid.
-/

namespace OMA.A153006

open OMA.S_oeis_a153006 PowerSeries

lemma coeff_ratio_mul (p : Polynomial ℕ) (D : ℕ) (hD : p.natDegree ≤ D) :
    coeff D (ratio * (p : PowerSeries ℕ)) + p.coeff D = 2 * p.eval 1 := by
  have hev : p.eval 1 = ∑ b ∈ Finset.range (D + 1), p.coeff b := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
    simp
  have h0 : coeff 0 ratio = 1 := by simp [ratio]
  have hk : ∀ k, coeff (k + 1) ratio = 2 := fun k => by simp [ratio]
  have hrefl : ∑ k ∈ Finset.range D, p.coeff (D - (k + 1)) = ∑ k ∈ Finset.range D, p.coeff k := by
    rw [← Finset.sum_range_reflect (fun k => p.coeff k) D]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    omega
  have hL : coeff D (ratio * (p : PowerSeries ℕ)) =
      2 * ∑ k ∈ Finset.range D, p.coeff k + p.coeff D := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    simp only [Polynomial.coeff_coe, hk, h0, Nat.sub_zero, one_mul]
    rw [← Finset.mul_sum, hrefl]
  rw [hL, hev, Finset.sum_range_succ]
  ring

lemma factor_eq (j n : ℕ) (hn : j + 1 ≤ n) :
    factor n = 1 + X ^ (2 ^ (j + 1) - 1) *
      (X ^ (2 ^ n - 2 ^ (j + 1)) + 2 * X ^ (2 ^ n - 2 ^ (j + 1) + 1)) := by
  have hpow : 2 ^ (j + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have hx1 : (X : PowerSeries ℕ) ^ (2 ^ n - 1) =
      X ^ (2 ^ (j + 1) - 1) * X ^ (2 ^ n - 2 ^ (j + 1)) := by
    rw [← pow_add]
    congr 1
    generalize 2 ^ (j + 1) = A at hpow h1 ⊢
    generalize 2 ^ n = B at hpow ⊢
    omega
  have hx2 : (X : PowerSeries ℕ) ^ (2 ^ n) =
      X ^ (2 ^ (j + 1) - 1) * X ^ (2 ^ n - 2 ^ (j + 1) + 1) := by
    rw [← pow_add]
    congr 1
    generalize 2 ^ (j + 1) = A at hpow h1 ⊢
    generalize 2 ^ n = B at hpow ⊢
    omega
  unfold factor
  rw [hx1, hx2]
  ring

lemma prod_tail (j N n : ℕ) (hN : N = 2 ^ (j + 1) - 1) (hn : j ≤ n) :
    ∃ U : PowerSeries ℕ, ∏ k ∈ Finset.Icc 1 n, factor k =
      (∏ k ∈ Finset.Icc 1 j, factor k) * (1 + X ^ N * U) := by
  subst hN
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ n hn ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨U + (X ^ (2 ^ (n + 1) - 2 ^ (j + 1)) + 2 * X ^ (2 ^ (n + 1) - 2 ^ (j + 1) + 1)) +
      X ^ (2 ^ (j + 1) - 1) * U *
        (X ^ (2 ^ (n + 1) - 2 ^ (j + 1)) + 2 * X ^ (2 ^ (n + 1) - 2 ^ (j + 1) + 1)), ?_⟩
    rw [Finset.prod_Icc_succ_top (by omega), hU, factor_eq j (n + 1) (by omega)]
    ring

lemma coe_pf (k : ℕ) :
    (((1 + Polynomial.X ^ (2 ^ k - 1) + Polynomial.C 2 * Polynomial.X ^ (2 ^ k) : Polynomial ℕ)) :
      PowerSeries ℕ) = factor k := by
  unfold factor
  rw [Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C,
    map_ofNat PowerSeries.C 2]

lemma coe_PP (j : ℕ) :
    ((∏ k ∈ Finset.Icc 1 j,
        (1 + Polynomial.X ^ (2 ^ k - 1) + Polynomial.C 2 * Polynomial.X ^ (2 ^ k) : Polynomial ℕ) :
          Polynomial ℕ) : PowerSeries ℕ) = ∏ k ∈ Finset.Icc 1 j, factor k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega),
      Polynomial.coe_mul, ih, coe_pf]

lemma eval_PP (j : ℕ) :
    (∏ k ∈ Finset.Icc 1 j,
      (1 + Polynomial.X ^ (2 ^ k - 1) + Polynomial.C 2 * Polynomial.X ^ (2 ^ k) :
        Polynomial ℕ)).eval 1 = 4 ^ j := by
  rw [Polynomial.eval_prod]
  simp

lemma natDegree_pf (k : ℕ) :
    (1 + Polynomial.X ^ (2 ^ k - 1) + Polynomial.C 2 * Polynomial.X ^ (2 ^ k) :
      Polynomial ℕ).natDegree ≤ 2 ^ k := by
  compute_degree

lemma coeff_pf (k : ℕ) :
    (1 + Polynomial.X ^ (2 ^ k - 1) + Polynomial.C 2 * Polynomial.X ^ (2 ^ k) :
      Polynomial ℕ).coeff (2 ^ k) = 2 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), if_neg (by omega),
    if_pos rfl]
  norm_num

lemma natDegree_PP (j : ℕ) :
    (∏ k ∈ Finset.Icc 1 j,
      (1 + Polynomial.X ^ (2 ^ k - 1) + Polynomial.C 2 * Polynomial.X ^ (2 ^ k) :
        Polynomial ℕ)).natDegree ≤ 2 ^ (j + 1) - 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    refine (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add ih (natDegree_pf (j + 1))).trans ?_)
    have h2 : 2 ≤ 2 ^ (j + 1) := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      omega
    have e2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
    rw [e2]
    generalize 2 ^ (j + 1) = A at h2 ⊢
    omega

lemma coeff_PP (j : ℕ) :
    (∏ k ∈ Finset.Icc 1 j,
      (1 + Polynomial.X ^ (2 ^ k - 1) + Polynomial.C 2 * Polynomial.X ^ (2 ^ k) :
        Polynomial ℕ)).coeff (2 ^ (j + 1) - 2) = 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e : 2 ^ (j + 1 + 1) - 2 = (2 ^ (j + 1) - 2) + 2 ^ (j + 1) := by
      have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      have e2 : 2 ^ (j + 1 + 1) = 4 * 2 ^ j := by rw [pow_succ, pow_succ]; ring
      rw [e1, e2]
      omega
    rw [Finset.prod_Icc_succ_top (by omega), e,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (natDegree_PP j) (natDegree_pf (j + 1)), ih, coeff_pf,
      pow_succ]

lemma key_PP (j : ℕ) :
    coeff (2 ^ (j + 1) - 2) (ratio * ∏ k ∈ Finset.Icc 1 j, factor k) + 2 ^ j = 2 * 4 ^ j := by
  have key := coeff_ratio_mul _ (2 ^ (j + 1) - 2) (natDegree_PP j)
  rw [eval_PP j, coe_PP j, coeff_PP j] at key
  exact key

lemma geom2 (k : ℕ) : ∑ t ∈ Finset.range (k + 1), 2 ^ t = 2 ^ (k + 1) - 1 := by
  have h : ∀ n : ℕ, ∑ t ∈ Finset.range n, 2 ^ t + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := h (k + 1)
  omega

lemma perfect_euclid (k : ℕ) (hq : (2 ^ (k + 1) - 1).Prime) :
    Nat.Perfect (2 ^ k * (2 ^ (k + 1) - 1)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hne : 2 ≠ 2 ^ (k + 1) - 1 := by
    rw [e2]
    omega
  have hcop : Nat.Coprime (2 ^ k) (2 ^ (k + 1) - 1) :=
    Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_two hq).mpr hne)
  have hs : ArithmeticFunction.sigma 1 (2 ^ (k + 1) - 1) = 2 ^ (k + 1) := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hq
    rw [pow_one] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    omega
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos (by positivity) hq.pos),
    ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, geom2, hs, e2]
  ring

lemma a_val (j : ℕ) : a (2 ^ (j + 1) - 1) = 2 ^ j * (2 ^ (j + 1) - 1) := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  obtain ⟨u, hu⟩ : ∃ u, 2 ^ j = u + 1 := ⟨2 ^ j - 1, by omega⟩
  have h2 : 2 ^ (j + 1) = 2 * (u + 1) := by rw [pow_succ, hu]; ring
  have h4 : 4 ^ j = (u + 1) * (u + 1) := by
    rw [← hu, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, pow_two]
  have hjN : j ≤ 2 * u + 1 := by
    have hlt : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  obtain ⟨U, hU⟩ := prod_tail j (2 * u + 1) (2 * u + 1) (by rw [h2]; omega) hjN
  have key := key_PP j
  rw [h2, show 2 * (u + 1) - 2 = 2 * u by omega, hu, h4] at key
  have hgoal : a (2 * u + 1) = (u + 1) * (2 * u + 1) := by
    unfold a
    rw [hU]
    have hsplit : X * ratio * ((∏ k ∈ Finset.Icc 1 j, factor k) * (1 + X ^ (2 * u + 1) * U)) =
        X * (ratio * ∏ k ∈ Finset.Icc 1 j, factor k) +
          X ^ (2 * u + 1 + 1) * (ratio * (∏ k ∈ Finset.Icc 1 j, factor k) * U) := by
      ring
    rw [hsplit, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero,
      PowerSeries.coeff_succ_X_mul]
    have e : (u + 1) * (2 * u + 1) + (u + 1) = 2 * ((u + 1) * (u + 1)) := by ring
    generalize coeff (2 * u) (ratio * ∏ k ∈ Finset.Icc 1 j, factor k) = c at key ⊢
    generalize (u + 1) * (2 * u + 1) = x at e ⊢
    generalize (u + 1) * (u + 1) = y at e key
    omega
  rw [h2, hu, show 2 * (u + 1) - 1 = 2 * u + 1 by omega]
  exact hgoal

end OMA.A153006

open OMA.S_oeis_a153006 OMA.A153006 in
theorem OMA.solution : type_of% @OMA.S_oeis_a153006.main := by
  have part1 : ∀ i : ℕ, a (2 ^ i - 1) = 2 ^ i * (2 ^ i - 1) / 2 := by
    intro i
    rcases i with _ | j
    · simp [a]
    · rw [a_val]
      have e : 2 ^ (j + 1) * (2 ^ (j + 1) - 1) = 2 * (2 ^ j * (2 ^ (j + 1) - 1)) := by
        rw [pow_succ]
        ring
      rw [e, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨part1, ?_⟩
  intro m hm
  rcases m with _ | k
  · norm_num at hm
  · have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    refine ⟨?_, ?_⟩
    · rw [part1, Nat.sub_add_cancel h1, mul_comm]
    · rw [a_val]
      exact perfect_euclid k hm
