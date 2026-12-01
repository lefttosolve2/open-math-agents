import OMAStatements.S_mo_335539

/-!
Work in a commutative ring with an element `x` such that `x ^ 10 = 0` (below: the quotient of `ℤ[X]`
by `X ^ 10`). The products `∏_{i ≤ j} (1 - x ^ i) ^ i` are computed for `j = 1, …, 9` by multiplying
by one factor at a time and discarding the multiples of `x ^ 10`; for `i ≥ 10` the factor
`(1 - x ^ i) ^ i` is `1`. So for every `N ≥ 9` the product equals
`1 - x - 2 x² - x³ + 4 x⁵ + 4 x⁶ + 7 x⁷ + 3 x⁸ - 2 x⁹`.

Back in `ℤ[X]`, the product and this polynomial differ by a multiple of `X ^ 10`, so they have the
same coefficients in degrees at most `9`.
-/

open Polynomial
open OMA.S_mo_335539

namespace MO335539

theorem base {R : Type} [CommRing R] (x : R) (hx : x ^ 10 = 0) :
    ∏ i ∈ Finset.Icc 1 9, (1 - x ^ i) ^ i
      = 1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 7 * x ^ 7
        + 3 * x ^ 8 + (-2) * x ^ 9 := by
  have hP : ∀ j : ℕ, ∏ i ∈ Finset.Icc 1 (j + 1), (1 - x ^ i) ^ i
      = (∏ i ∈ Finset.Icc 1 j, (1 - x ^ i) ^ i) * (1 - x ^ (j + 1)) ^ (j + 1) :=
    fun j => Finset.prod_Icc_succ_top (by omega) _
  have p0 : ∏ i ∈ Finset.Icc 1 0, (1 - x ^ i) ^ i = 1 := by simp
  have s1 : (1) * (1 - x ^ 1) ^ 1
      = 1 + (-1) * x := by
    ring
  have p1 : ∏ i ∈ Finset.Icc 1 1, (1 - x ^ i) ^ i
      = 1 + (-1) * x :=
    (hP 0).trans (by rw [p0]; exact s1)
  have s2 : (1 + (-1) * x) * (1 - x ^ 2) ^ 2
      = 1 + (-1) * x + (-2) * x ^ 2 + 2 * x ^ 3 + 1 * x ^ 4 + (-1) * x ^ 5 := by
    ring
  have p2 : ∏ i ∈ Finset.Icc 1 2, (1 - x ^ i) ^ i
      = 1 + (-1) * x + (-2) * x ^ 2
        + 2 * x ^ 3 + 1 * x ^ 4 + (-1) * x ^ 5 :=
    (hP 1).trans (by rw [p1]; exact s2)
  have s3 : (1 + (-1) * x + (-2) * x ^ 2 + 2 * x ^ 3 + 1 * x ^ 4 + (-1) * x ^ 5) * (1 - x ^ 3) ^ 3
      = 1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 4 + 5 * x ^ 5 + (-3) * x ^ 6
        + (-6) * x ^ 7 + (-3) * x ^ 8 + 5 * x ^ 9 := by
    linear_combination (4 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 1 * x ^ 4) * hx
  have p3 : ∏ i ∈ Finset.Icc 1 3, (1 - x ^ i) ^ i
      = 1 + (-1) * x + (-2) * x ^ 2
        + (-1) * x ^ 3 + 4 * x ^ 4 + 5 * x ^ 5 + (-3) * x ^ 6 + (-6) * x ^ 7 + (-3) * x ^ 8
        + 5 * x ^ 9 :=
    (hP 2).trans (by rw [p2]; exact s3)
  have s4 : (1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 4 + 5 * x ^ 5 + (-3) * x ^ 6
      + (-6) * x ^ 7 + (-3) * x ^ 8 + 5 * x ^ 9) * (1 - x ^ 4) ^ 4
      = 1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 9 * x ^ 5 + 5 * x ^ 6 + (-2) * x ^ 7
        + (-13) * x ^ 8 + (-21) * x ^ 9 := by
    linear_combination (18 * x + 32 * x ^ 2 + 14 * x ^ 3 + (-10) * x ^ 4 + (-32) * x ^ 5
      + (-33) * x ^ 6 + 9 * x ^ 7 + 10 * x ^ 8 + 23 * x ^ 9 + 16 * x ^ 10 + (-15) * x ^ 11
      + (-3) * x ^ 12 + (-6) * x ^ 13 + (-3) * x ^ 14 + 5 * x ^ 15) * hx
  have p4 : ∏ i ∈ Finset.Icc 1 4, (1 - x ^ i) ^ i
      = 1 + (-1) * x + (-2) * x ^ 2
        + (-1) * x ^ 3 + 9 * x ^ 5 + 5 * x ^ 6 + (-2) * x ^ 7 + (-13) * x ^ 8 + (-21) * x ^ 9 :=
    (hP 3).trans (by rw [p3]; exact s4)
  have s5 : (1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 9 * x ^ 5 + 5 * x ^ 6 + (-2) * x ^ 7
      + (-13) * x ^ 8 + (-21) * x ^ 9) * (1 - x ^ 5) ^ 5
      = 1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 10 * x ^ 6 + 8 * x ^ 7
        + (-8) * x ^ 8 + (-21) * x ^ 9 := by
    linear_combination ((-35) + (-35) * x + (-10) * x ^ 2 + 55 * x ^ 3 + 105 * x ^ 4
      + 80 * x ^ 5 + 60 * x ^ 6 + (-120) * x ^ 8 + (-210) * x ^ 9 + (-85) * x ^ 10
      + (-55) * x ^ 11 + 10 * x ^ 12 + 125 * x ^ 13 + 210 * x ^ 14 + 44 * x ^ 15 + 26 * x ^ 16
      + (-8) * x ^ 17 + (-64) * x ^ 18 + (-105) * x ^ 19 + (-9) * x ^ 20 + (-5) * x ^ 21
      + 2 * x ^ 22 + 13 * x ^ 23 + 21 * x ^ 24) * hx
  have p5 : ∏ i ∈ Finset.Icc 1 5, (1 - x ^ i) ^ i
      = 1 + (-1) * x + (-2) * x ^ 2
        + (-1) * x ^ 3 + 4 * x ^ 5 + 10 * x ^ 6 + 8 * x ^ 7 + (-8) * x ^ 8 + (-21) * x ^ 9 :=
    (hP 4).trans (by rw [p4]; exact s5)
  have s6 : (1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 10 * x ^ 6 + 8 * x ^ 7
      + (-8) * x ^ 8 + (-21) * x ^ 9) * (1 - x ^ 6) ^ 6
      = 1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 14 * x ^ 7
        + 4 * x ^ 8 + (-15) * x ^ 9 := by
    linear_combination ((-24) * x + (-45) * x ^ 2 + (-63) * x ^ 3 + 18 * x ^ 4 + 111 * x ^ 5
      + 60 * x ^ 7 + 130 * x ^ 8 + 140 * x ^ 9 + (-80) * x ^ 10 + (-295) * x ^ 11
      + (-80) * x ^ 13 + (-185) * x ^ 14 + (-175) * x ^ 15 + 130 * x ^ 16 + 405 * x ^ 17
      + 60 * x ^ 19 + 144 * x ^ 20 + 126 * x ^ 21 + (-108) * x ^ 22 + (-309) * x ^ 23
      + (-24) * x ^ 25 + (-59) * x ^ 26 + (-49) * x ^ 27 + 46 * x ^ 28 + 125 * x ^ 29
      + 4 * x ^ 31 + 10 * x ^ 32 + 8 * x ^ 33 + (-8) * x ^ 34 + (-21) * x ^ 35) * hx
  have p6 : ∏ i ∈ Finset.Icc 1 6, (1 - x ^ i) ^ i
      = 1 + (-1) * x + (-2) * x ^ 2
        + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 14 * x ^ 7 + 4 * x ^ 8 + (-15) * x ^ 9 :=
    (hP 5).trans (by rw [p5]; exact s6)
  have s7 : (1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 14 * x ^ 7
      + 4 * x ^ 8 + (-15) * x ^ 9) * (1 - x ^ 7) ^ 7
      = 1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 7 * x ^ 7
        + 11 * x ^ 8 + (-1) * x ^ 9 := by
    linear_combination (7 + (-28) * x ^ 2 + (-28) * x ^ 3 + (-77) * x ^ 4 + (-49) * x ^ 5
      + 63 * x ^ 6 + (-21) * x ^ 7 + 84 * x ^ 9 + 84 * x ^ 10 + 259 * x ^ 11 + 119 * x ^ 12
      + (-245) * x ^ 13 + 35 * x ^ 14 + (-140) * x ^ 16 + (-140) * x ^ 17 + (-455) * x ^ 18
      + (-175) * x ^ 19 + 455 * x ^ 20 + (-35) * x ^ 21 + 140 * x ^ 23 + 140 * x ^ 24
      + 469 * x ^ 25 + 161 * x ^ 26 + (-483) * x ^ 27 + 21 * x ^ 28 + (-84) * x ^ 30
      + (-84) * x ^ 31 + (-287) * x ^ 32 + (-91) * x ^ 33 + 301 * x ^ 34 + (-7) * x ^ 35
      + 28 * x ^ 37 + 28 * x ^ 38 + 97 * x ^ 39 + 29 * x ^ 40 + (-103) * x ^ 41 + 1 * x ^ 42
      + (-4) * x ^ 44 + (-4) * x ^ 45 + (-14) * x ^ 46 + (-4) * x ^ 47 + 15 * x ^ 48) * hx
  have p7 : ∏ i ∈ Finset.Icc 1 7, (1 - x ^ i) ^ i
      = 1 + (-1) * x + (-2) * x ^ 2
        + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 7 * x ^ 7 + 11 * x ^ 8 + (-1) * x ^ 9 :=
    (hP 6).trans (by rw [p6]; exact s7)
  have s8 : (1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 7 * x ^ 7
      + 11 * x ^ 8 + (-1) * x ^ 9) * (1 - x ^ 8) ^ 8
      = 1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 7 * x ^ 7
        + 3 * x ^ 8 + 7 * x ^ 9 := by
    linear_combination (16 + 8 * x + (-32) * x ^ 3 + (-32) * x ^ 4 + (-56) * x ^ 5
      + (-60) * x ^ 6 + (-20) * x ^ 7 + (-56) * x ^ 8 + (-28) * x ^ 9 + 112 * x ^ 11
      + 112 * x ^ 12 + 196 * x ^ 13 + 252 * x ^ 14 + 28 * x ^ 15 + 112 * x ^ 16 + 56 * x ^ 17
      + (-224) * x ^ 19 + (-224) * x ^ 20 + (-392) * x ^ 21 + (-546) * x ^ 22 + (-14) * x ^ 23
      + (-140) * x ^ 24 + (-70) * x ^ 25 + 280 * x ^ 27 + 280 * x ^ 28 + 490 * x ^ 29
      + 714 * x ^ 30 + (-14) * x ^ 31 + 112 * x ^ 32 + 56 * x ^ 33 + (-224) * x ^ 35
      + (-224) * x ^ 36 + (-392) * x ^ 37 + (-588) * x ^ 38 + 28 * x ^ 39 + (-56) * x ^ 40
      + (-28) * x ^ 41 + 112 * x ^ 43 + 112 * x ^ 44 + 196 * x ^ 45 + 300 * x ^ 46
      + (-20) * x ^ 47 + 16 * x ^ 48 + 8 * x ^ 49 + (-32) * x ^ 51 + (-32) * x ^ 52
      + (-56) * x ^ 53 + (-87) * x ^ 54 + 7 * x ^ 55 + (-2) * x ^ 56 + (-1) * x ^ 57
      + 4 * x ^ 59 + 4 * x ^ 60 + 7 * x ^ 61 + 11 * x ^ 62 + (-1) * x ^ 63) * hx
  have p8 : ∏ i ∈ Finset.Icc 1 8, (1 - x ^ i) ^ i
      = 1 + (-1) * x + (-2) * x ^ 2
        + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 7 * x ^ 7 + 3 * x ^ 8 + 7 * x ^ 9 :=
    (hP 7).trans (by rw [p7]; exact s8)
  have s9 : (1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 7 * x ^ 7
      + 3 * x ^ 8 + 7 * x ^ 9) * (1 - x ^ 9) ^ 9
      = 1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 7 * x ^ 7
        + 3 * x ^ 8 + (-2) * x ^ 9 := by
    linear_combination (9 + 18 * x + 9 * x ^ 2 + (-36) * x ^ 4 + (-36) * x ^ 5 + (-63) * x ^ 6
      + (-27) * x ^ 7 + (-27) * x ^ 8 + (-36) * x ^ 9 + (-72) * x ^ 10 + (-36) * x ^ 11
      + 144 * x ^ 13 + 144 * x ^ 14 + 252 * x ^ 15 + 108 * x ^ 16 + 168 * x ^ 17 + 84 * x ^ 18
      + 168 * x ^ 19 + 84 * x ^ 20 + (-336) * x ^ 22 + (-336) * x ^ 23 + (-588) * x ^ 24
      + (-252) * x ^ 25 + (-462) * x ^ 26 + (-126) * x ^ 27 + (-252) * x ^ 28 + (-126) * x ^ 29
      + 504 * x ^ 31 + 504 * x ^ 32 + 882 * x ^ 33 + 378 * x ^ 34 + 756 * x ^ 35 + 126 * x ^ 36
      + 252 * x ^ 37 + 126 * x ^ 38 + (-504) * x ^ 40 + (-504) * x ^ 41 + (-882) * x ^ 42
      + (-378) * x ^ 43 + (-798) * x ^ 44 + (-84) * x ^ 45 + (-168) * x ^ 46 + (-84) * x ^ 47
      + 336 * x ^ 49 + 336 * x ^ 50 + 588 * x ^ 51 + 252 * x ^ 52 + 552 * x ^ 53 + 36 * x ^ 54
      + 72 * x ^ 55 + 36 * x ^ 56 + (-144) * x ^ 58 + (-144) * x ^ 59 + (-252) * x ^ 60
      + (-108) * x ^ 61 + (-243) * x ^ 62 + (-9) * x ^ 63 + (-18) * x ^ 64 + (-9) * x ^ 65
      + 36 * x ^ 67 + 36 * x ^ 68 + 63 * x ^ 69 + 27 * x ^ 70 + 62 * x ^ 71 + 1 * x ^ 72
      + 2 * x ^ 73 + 1 * x ^ 74 + (-4) * x ^ 76 + (-4) * x ^ 77 + (-7) * x ^ 78 + (-3) * x ^ 79
      + (-7) * x ^ 80) * hx
  have p9 : ∏ i ∈ Finset.Icc 1 9, (1 - x ^ i) ^ i
      = 1 + (-1) * x + (-2) * x ^ 2
        + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 7 * x ^ 7 + 3 * x ^ 8 + (-2) * x ^ 9 :=
    (hP 8).trans (by rw [p8]; exact s9)
  exact p9

theorem all {R : Type} [CommRing R] (x : R) (hx : x ^ 10 = 0) (N : ℕ) (hN : 9 ≤ N) :
    ∏ i ∈ Finset.Icc 1 N, (1 - x ^ i) ^ i
      = 1 + (-1) * x + (-2) * x ^ 2 + (-1) * x ^ 3 + 4 * x ^ 5 + 4 * x ^ 6 + 7 * x ^ 7
        + 3 * x ^ 8 + (-2) * x ^ 9 := by
  induction N, hN using Nat.le_induction with
  | base => exact base x hx
  | succ N hN ih =>
    have h0 : x ^ (N + 1) = 0 := by
      have e : x ^ (N + 1) = x ^ 10 * x ^ (N - 9) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e, hx, zero_mul]
    rw [Finset.prod_Icc_succ_top (by omega), ih, h0, sub_zero, one_pow, mul_one]

end MO335539

open MO335539 in
theorem OMA.solution : type_of% @OMA.S_mo_335539.main := by
  intro N hN k hk
  have hx : (Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ 10}) X) ^ 10 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h1 := all _ hx N hN
  have h2 : Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ 10})
        (∏ i ∈ Finset.Icc 1 N, (1 - X ^ i) ^ i)
      = Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ 10})
        (1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + 4 * X ^ 5 + 4 * X ^ 6 + 7 * X ^ 7
          + 3 * X ^ 8 + (-2) * X ^ 9) := by
    simp only [map_prod, map_pow, map_sub, map_one, map_add, map_mul, map_neg, map_ofNat]
    exact h1
  obtain ⟨T, hT⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h2)
  have h3 : (∏ i ∈ Finset.Icc 1 N, (1 - X ^ i) ^ i : ℤ[X])
      = 1 + (-1) * X + (-2) * X ^ 2 + (-1) * X ^ 3 + 4 * X ^ 5 + 4 * X ^ 6 + 7 * X ^ 7
        + 3 * X ^ 8 + (-2) * X ^ 9 + X ^ 10 * T := by
    linear_combination hT
  rw [h3, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
  interval_cases k <;>
    simp [claimed, coeff_one, coeff_X, coeff_X_pow, coeff_ofNat_mul]
