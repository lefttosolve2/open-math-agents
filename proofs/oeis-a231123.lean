import OMAStatements.S_oeis_a231123
import Mathlib

namespace OEISA231123Proof

open Polynomial
open OMA.S_oeis_a231123

private def tCoeff (n i : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n + i) * (Nat.choose (n + i) (2 * i) : ℚ) * (2 * n + 1) / (2 * i + 1)

private lemma tCoeff_eq_zero_of_lt {n i : ℕ} (h : n < i) : tCoeff n i = 0 := by
  unfold tCoeff
  have hlt : n + i < 2 * i := by omega
  rw [Nat.choose_eq_zero_of_lt hlt]
  simp

private lemma choose_absorption (N m : ℕ) :
    ((m : ℚ) + 1) * (Nat.choose N (m + 1) : ℚ) = ((N : ℚ) - m) * (Nat.choose N m : ℚ) := by
  by_cases h : m ≤ N
  · have hnat := Nat.choose_succ_right_eq N m
    have hq : (Nat.choose N (m + 1) : ℚ) * ((m : ℚ) + 1) =
        (Nat.choose N m : ℚ) * ((N - m : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub h] at hq
    linarith
  · have h1 : N < m := by omega
    have h2 : N < m + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]
    simp

private lemma tCoeff_zero (n : ℕ) :
    tCoeff (n + 2) 0 + tCoeff n 0 + 2 * tCoeff (n + 1) 0 = 0 := by
  unfold tCoeff
  simp only [add_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.cast_add, Nat.cast_ofNat]
  rw [pow_add, pow_add]
  ring

private lemma tCoeff_succ (n j : ℕ) :
    tCoeff (n + 2) (j + 1) + tCoeff n (j + 1) + 2 * tCoeff (n + 1) (j + 1) =
      tCoeff (n + 1) j := by
  unfold tCoeff
  have hp1 : (Nat.choose (n + j + 3) (2 * j + 2) : ℚ) =
      (Nat.choose (n + j + 2) (2 * j + 1) : ℚ) + (Nat.choose (n + j + 2) (2 * j + 2) : ℚ) := by
    exact_mod_cast Nat.choose_succ_succ (n + j + 2) (2 * j + 1)
  have hp2 : (Nat.choose (n + j + 2) (2 * j + 2) : ℚ) =
      (Nat.choose (n + j + 1) (2 * j + 1) : ℚ) + (Nat.choose (n + j + 1) (2 * j + 2) : ℚ) := by
    exact_mod_cast Nat.choose_succ_succ (n + j + 1) (2 * j + 1)
  have hp3 : (Nat.choose (n + j + 2) (2 * j + 1) : ℚ) =
      (Nat.choose (n + j + 1) (2 * j) : ℚ) + (Nat.choose (n + j + 1) (2 * j + 1) : ℚ) := by
    exact_mod_cast Nat.choose_succ_succ (n + j + 1) (2 * j)
  have habs := choose_absorption (n + j + 1) (2 * j)
  push_cast at habs
  have ha1 : n + 2 + (j + 1) = n + j + 3 := by omega
  have ha2 : n + (j + 1) = n + j + 1 := by omega
  have ha3 : n + 1 + (j + 1) = n + j + 2 := by omega
  have ha4 : n + 1 + j = n + j + 1 := by omega
  have hb1 : 2 * (j + 1) = 2 * j + 2 := by omega
  rw [ha1, ha2, ha3, ha4, hb1]
  have hd1 : (2 * ((j : ℚ) + 1) + 1) ≠ 0 := by positivity
  have hd2 : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hd1, hd2]
  rw [hp1, hp3, hp2]
  have hp_sign1 : (-1 : ℚ) ^ (n + j + 3) = -((-1 : ℚ) ^ (n + j)) := by
    rw [pow_add]; ring
  have hp_sign2 : (-1 : ℚ) ^ (n + j + 1) = -((-1 : ℚ) ^ (n + j)) := by
    rw [pow_add]; ring
  have hp_sign3 : (-1 : ℚ) ^ (n + j + 2) = (-1 : ℚ) ^ (n + j) := by
    rw [pow_add]; ring
  rw [hp_sign1, hp_sign2, hp_sign3]
  linear_combination -4 * (-1 : ℚ) ^ (n + j) * habs

private def TAlg {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (z : R) : R :=
  ∑ i ∈ Finset.range (n + 1), algebraMap ℚ R (tCoeff n i) * z ^ (2 * i + 1)

private lemma TAlg_rat (n : ℕ) (k : ℤ) : TAlg n (k : ℚ) = T n k := by
  unfold TAlg T tCoeff
  rfl

private lemma TAlg_map {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (q : ℚ) :
    TAlg n (algebraMap ℚ R q) = algebraMap ℚ R (TAlg n q) := by
  unfold TAlg
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow]

private lemma TAlg_eq_sum_of_le {R : Type*} [CommRing R] [Algebra ℚ R]
    {n m : ℕ} (hnm : n ≤ m) (z : R) :
    TAlg n z = ∑ i ∈ Finset.range (m + 1), algebraMap ℚ R (tCoeff n i) * z ^ (2 * i + 1) := by
  unfold TAlg
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
  have hlt : n < i := by
    rw [Finset.mem_range] at hi
    omega
  rw [tCoeff_eq_zero_of_lt hlt, map_zero, zero_mul]

private lemma TAlg_recurrence {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (z : R) :
    TAlg (n + 2) z + TAlg n z + 2 * TAlg (n + 1) z = z ^ 2 * TAlg (n + 1) z := by
  conv_lhs =>
    rw [TAlg_eq_sum_of_le (m := n + 2) (by omega),
        TAlg_eq_sum_of_le (m := n + 2) (by omega),
        TAlg_eq_sum_of_le (m := n + 2) (by omega)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hcomb :
      ∑ x ∈ Finset.range (n + 2 + 1),
        (algebraMap ℚ R (tCoeff (n + 2) x) * z ^ (2 * x + 1) +
          algebraMap ℚ R (tCoeff n x) * z ^ (2 * x + 1) +
          2 * (algebraMap ℚ R (tCoeff (n + 1) x) * z ^ (2 * x + 1))) =
      ∑ x ∈ Finset.range (n + 2 + 1),
        algebraMap ℚ R (tCoeff (n + 2) x + tCoeff n x + 2 * tCoeff (n + 1) x) *
          z ^ (2 * x + 1) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_add, map_mul, map_ofNat]
    ring
  rw [hcomb, Finset.sum_range_succ']
  rw [tCoeff_zero, map_zero, zero_mul, add_zero]
  unfold TAlg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tCoeff_succ]
  have he : 2 * (j + 1) + 1 = 2 + (2 * j + 1) := by omega
  rw [he, pow_add]
  ring

private lemma TAlg_add_of_mul_eq_one {R : Type*} [CommRing R] [Algebra ℚ R]
    {x y : R} (hxy : x * y = 1) (n : ℕ) :
    TAlg n (x + y) = x ^ (2 * n + 1) + y ^ (2 * n + 1) := by
  suffices h : ∀ m : ℕ,
      TAlg m (x + y) = x ^ (2 * m + 1) + y ^ (2 * m + 1) ∧
      TAlg (m + 1) (x + y) = x ^ (2 * (m + 1) + 1) + y ^ (2 * (m + 1) + 1) from (h n).1
  intro m
  induction m with
  | zero =>
    constructor
    · unfold TAlg tCoeff
      simp
    · unfold TAlg tCoeff
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
      simp only [map_ofNat]
      linear_combination 3 * (x + y) * hxy
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hrec := TAlg_recurrence m (x + y)
    rw [ih.1, ih.2] at hrec
    have hpow1 : x ^ (2 * (m + 1 + 1) + 1) = x ^ 2 * x ^ (2 * (m + 1) + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : y ^ (2 * (m + 1 + 1) + 1) = y ^ 2 * y ^ (2 * (m + 1) + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow3 : x ^ (2 * (m + 1) + 1) = x ^ 2 * x ^ (2 * m + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow4 : y ^ (2 * (m + 1) + 1) = y ^ 2 * y ^ (2 * m + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow1, hpow2]
    have h1 : TAlg (m + 2) (x + y) =
        ((x + y) ^ 2 - 2) * (x ^ (2 * (m + 1) + 1) + y ^ (2 * (m + 1) + 1)) -
          (x ^ (2 * m + 1) + y ^ (2 * m + 1)) := by
      linear_combination hrec
    rw [h1, hpow3, hpow4]
    linear_combination
      (2 * x ^ 2 * x ^ (2 * m + 1) + 2 * y ^ 2 * y ^ (2 * m + 1) +
        (x * y + 1) * (x ^ (2 * m + 1) + y ^ (2 * m + 1))) * hxy

private lemma T_two (n : ℕ) : T n 2 = 2 := by
  have h := TAlg_add_of_mul_eq_one (R := ℚ) (x := (1 : ℚ)) (y := (1 : ℚ)) (by norm_num) n
  have h1 : (1 : ℚ) + 1 = ((2 : ℤ) : ℚ) := by norm_num
  rw [h1, TAlg_rat] at h
  norm_num at h
  exact h

private lemma T_real_add_inv (n : ℕ) {y : ℝ} (hy : y ≠ 0) :
    ((TAlg n (y + y⁻¹) : ℝ)) = y ^ (2 * n + 1) + (y⁻¹) ^ (2 * n + 1) :=
  TAlg_add_of_mul_eq_one (mul_inv_cancel₀ hy) n

private lemma quad_dvd_P (n : ℕ) (k : ℤ) :
    (X ^ 2 - C (k : ℚ) * X + 1 : ℚ[X]) ∣ P n (T n k) := by
  set Q : ℚ[X] := X ^ 2 - C (k : ℚ) * X + 1
  set I : Ideal ℚ[X] := Ideal.span {Q}
  let q : ℚ[X] →+* ℚ[X] ⧸ I := Ideal.Quotient.mk I
  let _ : Algebra ℚ (ℚ[X] ⧸ I) := RingHom.toAlgebra (q.comp C)
  have hQ0 : q Q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton Q))
  set x : ℚ[X] ⧸ I := q X
  set y : ℚ[X] ⧸ I := q (C (k : ℚ) - X)
  have hxy : x * y = 1 := by
    have hpoly : X * (C (k : ℚ) - X) = 1 - Q := by
      simp only [Q]
      ring
    calc
      x * y = q (X * (C (k : ℚ) - X)) := (map_mul q _ _).symm
      _ = q (1 - Q) := by rw [hpoly]
      _ = 1 - q Q := by rw [map_sub, map_one]
      _ = 1 := by rw [hQ0, sub_zero]
  have hadd : x + y = algebraMap ℚ (ℚ[X] ⧸ I) (k : ℚ) := by
    calc
      x + y = q (X + (C (k : ℚ) - X)) := (map_add q _ _).symm
      _ = q (C (k : ℚ)) := by ring_nf
      _ = algebraMap ℚ (ℚ[X] ⧸ I) (k : ℚ) := rfl
  have hT := TAlg_add_of_mul_eq_one hxy n
  rw [hadd, TAlg_map, TAlg_rat] at hT
  have hP0 : q (P n (T n k)) = 0 := by
    unfold P
    rw [map_add, map_sub, map_one, map_mul, map_pow, map_pow]
    change x ^ (4 * n + 2) - algebraMap ℚ (ℚ[X] ⧸ I) (T n k) * x ^ (2 * n + 1) + 1 = 0
    rw [hT]
    have hpow : x ^ (4 * n + 2) = x ^ (2 * n + 1) * x ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; omega
    have hmul : y ^ (2 * n + 1) * x ^ (2 * n + 1) = 1 := by
      rw [← mul_pow, mul_comm, hxy, one_pow]
    rw [hpow]
    linear_combination -hmul
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hP0)

private lemma P_monic (n : ℕ) (c : ℚ) (hn : 1 ≤ n) : (P n c).Monic := by
  unfold P
  have hdeg1 : (C c * X ^ (2 * n + 1) : ℚ[X]).degree < (X ^ (4 * n + 2) : ℚ[X]).degree := by
    calc
      (C c * X ^ (2 * n + 1) : ℚ[X]).degree ≤ (C c).degree + (X ^ (2 * n + 1)).degree :=
        degree_mul_le _ _
      _ ≤ 0 + (2 * n + 1 : ℕ) := by
        gcongr
        · exact degree_C_le
        · rw [degree_X_pow]
      _ < (4 * n + 2 : ℕ) := by
        rw [zero_add]
        exact_mod_cast (show 2 * n + 1 < 4 * n + 2 by omega)
      _ = (X ^ (4 * n + 2) : ℚ[X]).degree := by rw [degree_X_pow]
  have hm1 : (X ^ (4 * n + 2) - C c * X ^ (2 * n + 1) : ℚ[X]).Monic :=
    (monic_X_pow (4 * n + 2)).sub_of_left hdeg1
  have hdeg2 : (1 : ℚ[X]).degree < (X ^ (4 * n + 2) - C c * X ^ (2 * n + 1) : ℚ[X]).degree := by
    rw [degree_sub_eq_left_of_degree_lt hdeg1, degree_one, degree_X_pow]
    exact_mod_cast (show 0 < 4 * n + 2 by omega)
  exact hm1.add_of_left hdeg2

private lemma P_natDegree (n : ℕ) (c : ℚ) (hn : 1 ≤ n) : (P n c).natDegree = 4 * n + 2 := by
  unfold P
  have hdeg1 : (C c * X ^ (2 * n + 1) : ℚ[X]).degree < (X ^ (4 * n + 2) : ℚ[X]).degree := by
    calc
      (C c * X ^ (2 * n + 1) : ℚ[X]).degree ≤ (C c).degree + (X ^ (2 * n + 1)).degree :=
        degree_mul_le _ _
      _ ≤ 0 + (2 * n + 1 : ℕ) := by
        gcongr
        · exact degree_C_le
        · rw [degree_X_pow]
      _ < (4 * n + 2 : ℕ) := by
        rw [zero_add]
        exact_mod_cast (show 2 * n + 1 < 4 * n + 2 by omega)
      _ = (X ^ (4 * n + 2) : ℚ[X]).degree := by rw [degree_X_pow]
  have hdeg2 : (1 : ℚ[X]).degree < (X ^ (4 * n + 2) - C c * X ^ (2 * n + 1) : ℚ[X]).degree := by
    rw [degree_sub_eq_left_of_degree_lt hdeg1, degree_one, degree_X_pow]
    exact_mod_cast (show 0 < 4 * n + 2 by omega)
  rw [natDegree_eq_of_degree_eq_some]
  rw [degree_add_eq_left_of_degree_lt hdeg2, degree_sub_eq_left_of_degree_lt hdeg1, degree_X_pow]

private lemma quad_natDegree (k : ℚ) : (X ^ 2 - C k * X + 1 : ℚ[X]).natDegree = 2 := by
  have h1 : (C k * X : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by
    calc
      (C k * X : ℚ[X]).degree ≤ (C k).degree + X.degree := degree_mul_le _ _
      _ ≤ 0 + 1 := by
        gcongr
        · exact degree_C_le
        · rw [degree_X]
      _ < (2 : ℕ) := by norm_num
      _ = (X ^ 2 : ℚ[X]).degree := by rw [degree_X_pow]
  have h2 : (1 : ℚ[X]).degree < (X ^ 2 - C k * X : ℚ[X]).degree := by
    rw [degree_sub_eq_left_of_degree_lt h1, degree_one, degree_X_pow]
    norm_num
  rw [natDegree_eq_of_degree_eq_some]
  rw [degree_add_eq_left_of_degree_lt h2, degree_sub_eq_left_of_degree_lt h1, degree_X_pow]

private lemma not_irreducible_P_T (n : ℕ) (hn : 1 ≤ n) (k : ℤ) :
    ¬ Irreducible (P n (T n k)) := by
  obtain ⟨R, hR⟩ := quad_dvd_P n k
  set Q : ℚ[X] := X ^ 2 - C (k : ℚ) * X + 1
  have hP_ne : P n (T n k) ≠ 0 := (P_monic n (T n k) hn).ne_zero
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hR
    exact hP_ne hR
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    exact hP_ne hR
  have hQ_deg : Q.natDegree = 2 := quad_natDegree (k : ℚ)
  have hP_deg : (P n (T n k)).natDegree = 4 * n + 2 := P_natDegree n (T n k) hn
  have hdeg_mul : (P n (T n k)).natDegree = Q.natDegree + R.natDegree := by
    rw [hR, natDegree_mul hQ_ne hR_ne]
  have hR_deg : R.natDegree = 4 * n := by omega
  intro hirr
  rcases hirr.isUnit_or_isUnit hR with hQu | hRu
  · have := natDegree_eq_zero_of_isUnit hQu
    omega
  · have := natDegree_eq_zero_of_isUnit hRu
    omega

/-! ### Converse for prime p = 2n + 1 and c ≥ 3 -/

private lemma not_rat_sq_sub_four {c : ℤ} (hc : 3 ≤ c) (q : ℚ) :
    q ^ 2 ≠ (c : ℚ) ^ 2 - 4 := by
  intro hq
  have hqnum : (q.num : ℚ) ^ 2 = ((c : ℚ) ^ 2 - 4) * (q.den : ℚ) ^ 2 := by
    have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [hqeq, div_pow] at hq
    exact (div_eq_iff (pow_ne_zero 2 hden)).mp hq
  have hint : q.num ^ 2 = (c ^ 2 - 4) * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hqnum
  set m : ℕ := q.num.natAbs
  have hm_sq : (m : ℤ) ^ 2 = q.num ^ 2 := by
    simp [m]
  have hdvd_int : (q.den : ℤ) ∣ (m : ℤ) ^ 2 := by
    rw [hm_sq, hint]
    exact ⟨(c ^ 2 - 4) * (q.den : ℤ), by ring⟩
  have hdvd_nat : q.den ∣ m ^ 2 := by
    exact_mod_cast hdvd_int
  have hcop : Nat.Coprime q.den (m ^ 2) := (q.reduced.symm).pow_right 2
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa [sq] using hdvd_nat))
  rw [hden1] at hint
  simp only [Nat.cast_one, one_pow, mul_one] at hint
  rw [← hm_sq] at hint
  by_cases hmc : (m : ℤ) ≤ c - 1
  · nlinarith
  · have hcm : c ≤ (m : ℤ) := by omega
    nlinarith

private lemma sqrt_sub_four_irrational {c : ℤ} (hc : 3 ≤ c) (q : ℚ) :
    (q : ℝ) ≠ Real.sqrt ((c : ℝ) ^ 2 - 4) := by
  intro h
  have hD : (0 : ℝ) ≤ (c : ℝ) ^ 2 - 4 := by
    have hc' : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    nlinarith
  have hsq : (q : ℝ) ^ 2 = (c : ℝ) ^ 2 - 4 := by
    rw [h, Real.sq_sqrt hD]
  have hq : q ^ 2 = (c : ℚ) ^ 2 - 4 := by
    exact_mod_cast hsq
  exact not_rat_sq_sub_four hc q hq

private lemma quad_rep_unique {c : ℤ} (hc : 3 ≤ c) {a₁ b₁ a₂ b₂ : ℚ}
    (h : (a₁ : ℝ) + (b₁ : ℝ) * Real.sqrt ((c : ℝ) ^ 2 - 4) =
      (a₂ : ℝ) + (b₂ : ℝ) * Real.sqrt ((c : ℝ) ^ 2 - 4)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    by_contra hne
    have hne' : (b₁ : ℝ) - (b₂ : ℝ) ≠ 0 := by
      have : ((b₁ - b₂ : ℚ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
      push_cast at this
      exact this
    have hs : (((a₂ - a₁) / (b₁ - b₂) : ℚ) : ℝ) = Real.sqrt ((c : ℝ) ^ 2 - 4) := by
      push_cast
      rw [div_eq_iff hne']
      linarith
    exact sqrt_sub_four_irrational hc ((a₂ - a₁) / (b₁ - b₂)) hs
  subst hb
  have ha : (a₁ : ℝ) = (a₂ : ℝ) := by linarith
  exact ⟨Rat.cast_injective ha, rfl⟩

private noncomputable def quadSubfield (c : ℤ) (hc : 3 ≤ c) : Subfield ℝ where
  carrier := { r : ℝ | ∃ a b : ℚ, r = (a : ℝ) + (b : ℝ) * Real.sqrt ((c : ℝ) ^ 2 - 4) }
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  neg_mem' := by
    rintro x ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem' := by
    rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    have hD : (0 : ℝ) ≤ (c : ℝ) ^ 2 - 4 := by
      have hc' : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      nlinarith
    refine ⟨a₁ * a₂ + b₁ * b₂ * ((c : ℚ) ^ 2 - 4), a₁ * b₂ + b₁ * a₂, ?_⟩
    push_cast
    have hsq := Real.sq_sqrt hD
    linear_combination (b₁ : ℝ) * (b₂ : ℝ) * hsq
  inv_mem' := by
    rintro x ⟨a, b, rfl⟩
    set s : ℝ := Real.sqrt ((c : ℝ) ^ 2 - 4)
    have hD : (0 : ℝ) ≤ (c : ℝ) ^ 2 - 4 := by
      have hc' : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      nlinarith
    have hsq : s ^ 2 = (c : ℝ) ^ 2 - 4 := Real.sq_sqrt hD
    by_cases hzero : a = 0 ∧ b = 0
    · rcases hzero with ⟨rfl, rfl⟩
      exact ⟨0, 0, by simp⟩
    · set normQ : ℚ := a ^ 2 - b ^ 2 * ((c : ℚ) ^ 2 - 4)
      have hnorm_ne : normQ ≠ 0 := by
        intro hn0
        by_cases hb0 : b = 0
        · subst hb0
          have ha0 : a = 0 := by
            simp only [normQ, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero] at hn0
            exact sq_eq_zero_iff.mp hn0
          exact hzero ⟨ha0, rfl⟩
        · have hq : (a / b) ^ 2 = (c : ℚ) ^ 2 - 4 := by
            rw [div_pow, div_eq_iff (pow_ne_zero 2 hb0)]
            linarith [show a ^ 2 - b ^ 2 * ((c : ℚ) ^ 2 - 4) = 0 from hn0]
          exact not_rat_sq_sub_four hc (a / b) hq
      have hnormR_ne : (a : ℝ) ^ 2 - (b : ℝ) ^ 2 * ((c : ℝ) ^ 2 - 4) ≠ 0 := by
        have : (normQ : ℝ) ≠ 0 := by exact_mod_cast hnorm_ne
        push_cast [normQ] at this
        exact this
      refine ⟨a / normQ, -b / normQ, ?_⟩
      have hmul : ((a : ℝ) + (b : ℝ) * s) *
          (((a / normQ : ℚ) : ℝ) + (((-b / normQ : ℚ) : ℝ) * s)) = 1 := by
        push_cast [normQ]
        field_simp [hnormR_ne]
        linear_combination -(b : ℝ) ^ 2 * hsq
      exact inv_eq_of_mul_eq_one_right hmul

private noncomputable def quadConj (c : ℤ) (hc : 3 ≤ c) :
    quadSubfield c hc →+* quadSubfield c hc :=
  let s : ℝ := Real.sqrt ((c : ℝ) ^ 2 - 4)
  let aOf : quadSubfield c hc → ℚ := fun x => x.2.choose
  let bOf : quadSubfield c hc → ℚ := fun x => x.2.choose_spec.choose
  have hspec : ∀ x : quadSubfield c hc, (x : ℝ) = (aOf x : ℝ) + (bOf x : ℝ) * s :=
    fun x => x.2.choose_spec.choose_spec
  let f : quadSubfield c hc → quadSubfield c hc := fun x =>
    ⟨(aOf x : ℝ) - (bOf x : ℝ) * s, ⟨aOf x, -bOf x, by push_cast; ring⟩⟩
  have hf : ∀ (x : quadSubfield c hc) (p q : ℚ),
      (x : ℝ) = (p : ℝ) + (q : ℝ) * s → (f x : ℝ) = (p : ℝ) - (q : ℝ) * s := by
    intro x p q hx
    have huniq := quad_rep_unique hc ((hspec x).symm.trans hx)
    simp only [f, huniq.1, huniq.2]
  { toFun := f
    map_one' := by
      apply Subtype.ext
      simpa using hf 1 1 0 (by simp)
    map_zero' := by
      apply Subtype.ext
      simpa using hf 0 0 0 (by simp)
    map_add' := fun x y => by
      apply Subtype.ext
      have hxy : ((x + y : quadSubfield c hc) : ℝ) =
          ((aOf x + aOf y : ℚ) : ℝ) + ((bOf x + bOf y : ℚ) : ℝ) * s := by
        change (x : ℝ) + (y : ℝ) = _
        rw [hspec x, hspec y]
        push_cast; ring
      rw [hf (x + y) (aOf x + aOf y) (bOf x + bOf y) hxy]
      change _ = (f x : ℝ) + (f y : ℝ)
      rw [hf x (aOf x) (bOf x) (hspec x), hf y (aOf y) (bOf y) (hspec y)]
      push_cast; ring
    map_mul' := fun x y => by
      apply Subtype.ext
      have hD : (0 : ℝ) ≤ (c : ℝ) ^ 2 - 4 := by
        have hc' : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        nlinarith
      have hsq : s ^ 2 = (c : ℝ) ^ 2 - 4 := Real.sq_sqrt hD
      have hxy : ((x * y : quadSubfield c hc) : ℝ) =
          ((aOf x * aOf y + bOf x * bOf y * ((c : ℚ) ^ 2 - 4) : ℚ) : ℝ) +
          ((aOf x * bOf y + bOf x * aOf y : ℚ) : ℝ) * s := by
        change (x : ℝ) * (y : ℝ) = _
        rw [hspec x, hspec y]
        push_cast
        linear_combination (bOf x : ℝ) * (bOf y : ℝ) * hsq
      rw [hf (x * y) _ _ hxy]
      change _ = (f x : ℝ) * (f y : ℝ)
      rw [hf x (aOf x) (bOf x) (hspec x), hf y (aOf y) (bOf y) (hspec y)]
      push_cast
      linear_combination -(bOf x : ℝ) * (bOf y : ℝ) * hsq }

private lemma quadConj_apply {c : ℤ} (hc : 3 ≤ c) (x : quadSubfield c hc) (a b : ℚ)
    (hx : (x : ℝ) = (a : ℝ) + (b : ℝ) * Real.sqrt ((c : ℝ) ^ 2 - 4)) :
    (quadConj c hc x : ℝ) = (a : ℝ) - (b : ℝ) * Real.sqrt ((c : ℝ) ^ 2 - 4) := by
  have hspec := x.2.choose_spec.choose_spec
  have huniq := quad_rep_unique hc (hspec.symm.trans hx)
  exact congrArg₂ (fun u v : ℚ => (u : ℝ) - (v : ℝ) * Real.sqrt ((c : ℝ) ^ 2 - 4)) huniq.1 huniq.2

private lemma quadConj_rat {c : ℤ} (hc : 3 ≤ c) (q : ℚ) :
    quadConj c hc (algebraMap ℚ (quadSubfield c hc) q) = algebraMap ℚ (quadSubfield c hc) q := by
  apply Subtype.ext
  have hx : ((algebraMap ℚ (quadSubfield c hc) q : quadSubfield c hc) : ℝ) =
      (q : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt ((c : ℝ) ^ 2 - 4) := by
    simp
  rw [quadConj_apply hc _ q 0 hx]
  simp

private lemma quadConj_add_mem_rat {c : ℤ} (hc : 3 ≤ c) (x : quadSubfield c hc) :
    ∃ q : ℚ, ((x + quadConj c hc x : quadSubfield c hc) : ℝ) = (q : ℝ) := by
  rcases x.2 with ⟨a, b, hx⟩
  refine ⟨2 * a, ?_⟩
  change (x : ℝ) + (quadConj c hc x : ℝ) = ((2 * a : ℚ) : ℝ)
  rw [quadConj_apply hc x a b hx, hx]
  push_cast; ring

private lemma norm_eval_zero_monic_dvd_X_pow_sub
    {p : ℕ} (hp : p ≠ 0) {t u : ℝ} (hu : 0 ≤ u) (hup : u ^ p = t)
    {g : ℂ[X]} (hg_monic : g.Monic) (hdvd : g ∣ X ^ p - C (t : ℂ)) :
    ‖g.coeff 0‖ = u ^ g.natDegree := by
  have hsplits : g.Splits := IsAlgClosed.splits g
  have hg_prod : g = (g.roots.map fun r => X - C r).prod := by
    have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg_monic
      (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
    exact this.symm
  have hcard : g.roots.card = g.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
  have hcoeff0 : g.coeff 0 = (g.roots.map fun r => -r).prod := by
    conv_lhs => rw [Polynomial.coeff_zero_eq_eval_zero, hg_prod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := fun s =>
    Multiset.induction_on s (by simp) (fun a t ih => by simp [ih])
  rw [hcoeff0, hnorm_mprod, Multiset.map_map]
  have hmap : (g.roots.map (fun r => ‖-r‖)) = Multiset.replicate g.roots.card u := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp, fun y hy => ?_⟩
    rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
    rw [norm_neg]
    have hroot_g : g.IsRoot r := Polynomial.isRoot_of_mem_roots hr
    have hroot_Xp : (X ^ p - C (t : ℂ)).IsRoot r := by
      rcases hdvd with ⟨q, hq⟩
      rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hroot_g.eq_zero, zero_mul]
    have hrp : r ^ p = (t : ℂ) := by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hroot_Xp
      exact hroot_Xp
    have hnorm_p : ‖r‖ ^ p = u ^ p := by
      rw [← norm_pow, hrp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hup ▸ pow_nonneg hu p),
        hup]
    exact (pow_left_inj₀ (norm_nonneg r) hu hp).mp hnorm_p
  change (g.roots.map (fun r => ‖-r‖)).prod = u ^ g.natDegree
  rw [hmap, Multiset.prod_replicate, hcard]

private lemma converse_prime {n : ℕ} (hn : 1 ≤ n) (hp : (2 * n + 1).Prime)
    {c : ℤ} (hc : 2 ≤ c) (hred : ¬ Irreducible (P n (c : ℚ))) :
    ∃ k : ℤ, 2 ≤ k ∧ (c : ℚ) = T n k := by
  by_cases hc2 : c = 2
  · subst hc2
    exact ⟨2, le_rfl, (T_two n).symm⟩
  have hc3 : 3 ≤ c := by omega
  set p : ℕ := 2 * n + 1
  have hp_pos : 0 < p := hp.pos
  have hp_ne : p ≠ 0 := hp.ne_zero
  set s : ℝ := Real.sqrt ((c : ℝ) ^ 2 - 4)
  have hD_pos : (0 : ℝ) < (c : ℝ) ^ 2 - 4 := by
    have hc' : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc3
    nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
  have hs_sq : s ^ 2 = (c : ℝ) ^ 2 - 4 := Real.sq_sqrt hD_pos.le
  set t : ℝ := ((c : ℝ) + s) / 2
  have hs_gt1 : 1 < s := by
    have hc' : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc3
    nlinarith [hs_sq, hs_pos]
  have ht_gt1 : 1 < t := by
    have hc' : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc3
    dsimp only [t]; linarith
  have ht_pos : 0 < t := by linarith
  have ht_inv : t⁻¹ = ((c : ℝ) - s) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    dsimp only [t]
    nlinarith [hs_sq]
  have ht_add_inv : t + t⁻¹ = (c : ℝ) := by
    rw [ht_inv]; dsimp only [t]; ring
  set u : ℝ := t ^ ((1 : ℝ) / (p : ℝ))
  have hu_gt1 : 1 < u := Real.one_lt_rpow ht_gt1 (by positivity)
  have hu_pos : 0 < u := by linarith
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hup : u ^ p = t := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
    rw [one_div_mul_cancel hpR, Real.rpow_one]
  have hP_root_u : Polynomial.aeval u (P n (c : ℚ)) = 0 := by
    unfold P
    simp only [map_add, map_sub, map_one, map_mul, map_pow, aeval_X, aeval_C,
      eq_ratCast, Rat.cast_intCast]
    have h4 : u ^ (4 * n + 2) = t ^ 2 := by
      have : 4 * n + 2 = p * 2 := by dsimp only [p]; omega
      rw [this, pow_mul, hup]
    rw [h4, show 2 * n + 1 = p from rfl, hup, ← ht_add_inv]
    have hmul : t⁻¹ * t = 1 := inv_mul_cancel₀ ht_pos.ne'
    linear_combination -hmul
  -- Extract a proper factor A ∈ ℚ[X] of P n c with u as a root
  have hP_not_unit : ¬ IsUnit (P n (c : ℚ)) := by
    intro huP
    have := natDegree_eq_zero_of_isUnit huP
    have := P_natDegree n (c : ℚ) hn
    omega
  have hfact : ∃ A B : ℚ[X], P n (c : ℚ) = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
    by_contra hno
    push Not at hno
    exact hred ⟨hP_not_unit, fun A B hAB => by
      by_cases hAu : IsUnit A
      · exact Or.inl hAu
      · exact Or.inr (hno A B hAB hAu)⟩
  rcases hfact with ⟨A₁, B₁, hPAB, hA₁u, hB₁u⟩
  have hP_ne : P n (c : ℚ) ≠ 0 := (P_monic n (c : ℚ) hn).ne_zero
  have hA₁_ne : A₁ ≠ 0 := fun h0 => hP_ne (by rw [hPAB, h0, zero_mul])
  have hB₁_ne : B₁ ≠ 0 := fun h0 => hP_ne (by rw [hPAB, h0, mul_zero])
  have hA₁_deg_pos : 1 ≤ A₁.natDegree := by
    by_contra h0
    have hd0 : A₁.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hA₁u hA₁_ne
    exact hA₁u (Polynomial.isUnit_C.mpr (Ne.isUnit (fun hc0 => hA₁_ne (by simp [hc0]))))
  have hB₁_deg_pos : 1 ≤ B₁.natDegree := by
    by_contra h0
    have hd0 : B₁.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hB₁u hB₁_ne
    exact hB₁u (Polynomial.isUnit_C.mpr (Ne.isUnit (fun hc0 => hB₁_ne (by simp [hc0]))))
  have hdeg_sum : A₁.natDegree + B₁.natDegree = 2 * p := by
    have := P_natDegree n (c : ℚ) hn
    rw [hPAB, natDegree_mul hA₁_ne hB₁_ne] at this
    dsimp only [p]; omega
  have hroot_or : Polynomial.aeval u A₁ = 0 ∨ Polynomial.aeval u B₁ = 0 := by
    rw [hPAB, map_mul, mul_eq_zero] at hP_root_u
    exact hP_root_u
  have hA_exists : ∃ A : ℚ[X], A ≠ 0 ∧ A.natDegree < 2 * p ∧ Polynomial.aeval u A = 0 := by
    rcases hroot_or with hAroot | hBroot
    · exact ⟨A₁, hA₁_ne, by omega, hAroot⟩
    · exact ⟨B₁, hB₁_ne, by omega, hBroot⟩
  rcases hA_exists with ⟨A, hA_ne, hA_deg, hA_root⟩
  -- Work in K = ℚ(√(c^2 - 4)) ⊆ ℝ
  set K := quadSubfield c hc3
  let σ : K →+* K := quadConj c hc3
  let tK : K := ⟨t, ⟨(c : ℚ) / 2, 1 / 2, by dsimp only [t]; push_cast; ring⟩⟩
  have hσ_tK : σ tK = tK⁻¹ := by
    apply Subtype.ext
    have ht_rep : (tK : ℝ) = ((c : ℚ) / 2 : ℚ) + ((1 / 2 : ℚ) : ℝ) * s := by
      change t = _; dsimp only [t]; push_cast; ring
    rw [quadConj_apply hc3 tK ((c : ℚ) / 2) (1 / 2) ht_rep]
    change _ = t⁻¹
    rw [ht_inv]; push_cast; ring
  have htK_ne_inv : tK ≠ tK⁻¹ := by
    intro heq
    have hval : (tK : ℝ) = (tK⁻¹ : ℝ) := congrArg Subtype.val heq
    change t = t⁻¹ at hval
    rw [ht_inv] at hval
    dsimp only [t] at hval
    linarith [hs_pos]
  set AK : K[X] := A.map (algebraMap ℚ K)
  set F : K[X] := X ^ p - C tK
  have hF_monic : F.Monic := Polynomial.monic_X_pow_sub_C tK hp_ne
  have hF_ne : F ≠ 0 := hF_monic.ne_zero
  have hF_deg : F.natDegree = p := Polynomial.natDegree_X_pow_sub_C
  set g₀ : K[X] := EuclideanDomain.gcd AK F
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    exact hF_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  set g : K[X] := C g₀.leadingCoeff⁻¹ * g₀
  have hlc_ne : g₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hC_cancel : (C g₀.leadingCoeff⁻¹ : K[X]) * C g₀.leadingCoeff = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hlc_ne, C_1]
  have hg_dvd_AK : g ∣ AK := by
    rcases EuclideanDomain.gcd_dvd_left AK F with ⟨q, hq⟩
    refine ⟨C g₀.leadingCoeff * q, ?_⟩
    calc
      AK = g₀ * q := hq
      _ = (1 : K[X]) * g₀ * q := by ring
      _ = (C g₀.leadingCoeff⁻¹ * C g₀.leadingCoeff) * g₀ * q := by rw [hC_cancel]
      _ = (C g₀.leadingCoeff⁻¹ * g₀) * (C g₀.leadingCoeff * q) := by ring
  have hg_dvd_F : g ∣ F := by
    rcases EuclideanDomain.gcd_dvd_right AK F with ⟨q, hq⟩
    refine ⟨C g₀.leadingCoeff * q, ?_⟩
    calc
      F = g₀ * q := hq
      _ = (1 : K[X]) * g₀ * q := by ring
      _ = (C g₀.leadingCoeff⁻¹ * C g₀.leadingCoeff) * g₀ * q := by rw [hC_cancel]
      _ = (C g₀.leadingCoeff⁻¹ * g₀) * (C g₀.leadingCoeff * q) := by ring
  -- Evaluate g at u ∈ ℝ via K.subtype
  have hAK_u : Polynomial.eval₂ K.subtype u AK = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomp : K.subtype.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := RingHom.ext fun q => by simp
    rw [hcomp]
    exact hA_root
  have hF_u : Polynomial.eval₂ K.subtype u F = 0 := by
    simp only [F, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change u ^ p - t = 0
    linarith [hup]
  have hg_u : Polynomial.eval₂ K.subtype u g = 0 := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab AK F
    have hg₀_u : Polynomial.eval₂ K.subtype u g₀ = 0 := by
      change Polynomial.eval₂ K.subtype u (EuclideanDomain.gcd AK F) = 0
      rw [hbez, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hAK_u, hF_u]
      simp
    simp only [g, Polynomial.eval₂_mul, Polynomial.eval₂_C, hg₀_u, mul_zero]
  set d : ℕ := g.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic hd0
    rw [hg1, Polynomial.eval₂_one] at hg_u
    exact one_ne_zero hg_u
  have hd_le : d ≤ p := by
    rw [← hF_deg]
    exact Polynomial.natDegree_le_of_dvd hg_dvd_F hF_ne
  have hd_lt : d < p := by
    by_contra hge
    have hdp : d = p := by omega
    have hg_eq_F : g = F := by
      rcases hg_dvd_F with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 => hF_ne (by rw [hq, h0, mul_zero])
      have hq_deg : q.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hq
        rw [hF_deg, Polynomial.natDegree_mul hg_monic.ne_zero hq_ne] at this
        omega
      have hq_lc : q.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hq
        rw [hF_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hg_monic.leadingCoeff, one_mul] at this
        exact this.symm
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, Polynomial.leadingCoeff_C] at hq_lc
        rw [hq_lc, C_1]
      rw [hq, hq1, mul_one]
    have hF_dvd_AK : F ∣ AK := hg_eq_F ▸ hg_dvd_AK
    -- Apply σ to F ∣ AK
    have hAK_map : AK.map σ = AK := by
      rw [Polynomial.map_map]
      congr 1
      ext q
      exact congrArg Subtype.val (quadConj_rat hc3 q)
    have hF_map : F.map σ = X ^ p - C tK⁻¹ := by
      simp only [F, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        hσ_tK]
    have hF'_dvd_AK : (X ^ p - C tK⁻¹) ∣ AK := by
      rcases hF_dvd_AK with ⟨q, hq⟩
      refine ⟨q.map σ, ?_⟩
      have := congrArg (Polynomial.map σ) hq
      rw [Polynomial.map_mul, hAK_map, hF_map] at this
      exact this
    have hcop : IsCoprime F (X ^ p - C tK⁻¹) := by
      have hdiff_ne : tK⁻¹ - tK ≠ 0 := sub_ne_zero.mpr htK_ne_inv.symm
      refine ⟨C (tK⁻¹ - tK)⁻¹, -C (tK⁻¹ - tK)⁻¹, ?_⟩
      dsimp only [F]
      have hsub : (X ^ p - C tK : K[X]) - (X ^ p - C tK⁻¹) = C (tK⁻¹ - tK) := by
        rw [map_sub]; ring
      calc
        C (tK⁻¹ - tK)⁻¹ * (X ^ p - C tK) + -C (tK⁻¹ - tK)⁻¹ * (X ^ p - C tK⁻¹)
            = C (tK⁻¹ - tK)⁻¹ * ((X ^ p - C tK) - (X ^ p - C tK⁻¹)) := by ring
        _ = C (tK⁻¹ - tK)⁻¹ * C (tK⁻¹ - tK) := by rw [hsub]
        _ = C ((tK⁻¹ - tK)⁻¹ * (tK⁻¹ - tK)) := by rw [← C_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hdiff_ne, C_1]
    have hmul_dvd : F * (X ^ p - C tK⁻¹) ∣ AK := hcop.mul_dvd hF_dvd_AK hF'_dvd_AK
    have hAK_ne : AK ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hA_ne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hmul_dvd hAK_ne
    have hF'_monic : (X ^ p - C tK⁻¹ : K[X]).Monic := Polynomial.monic_X_pow_sub_C tK⁻¹ hp_ne
    rw [Polynomial.natDegree_mul hF_ne hF'_monic.ne_zero, hF_deg,
      Polynomial.natDegree_X_pow_sub_C,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective] at hdeg_le
    omega
  -- Use complex roots of g to show u^d = |g.coeff 0| ∈ K
  let toC : K →+* ℂ := Complex.ofRealHom.comp K.subtype
  have htoC_tK : toC tK = (t : ℂ) := rfl
  have hgC_monic : (g.map toC).Monic := hg_monic.map toC
  have hgC_dvd : g.map toC ∣ X ^ p - C (t : ℂ) := by
    rcases hg_dvd_F with ⟨q, hq⟩
    refine ⟨q.map toC, ?_⟩
    have := congrArg (Polynomial.map toC) hq
    rw [Polynomial.map_mul] at this
    simpa only [F, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      htoC_tK] using this
  have hnorm0 := norm_eval_zero_monic_dvd_X_pow_sub hp_ne hu_pos.le hup hgC_monic hgC_dvd
  have hdegC : (g.map toC).natDegree = d := hg_monic.natDegree_map toC
  rw [hdegC, Polynomial.coeff_map] at hnorm0
  have habs_g0 : |(g.coeff 0 : ℝ)| = u ^ d := by
    have h1 : ‖toC (g.coeff 0)‖ = |(g.coeff 0 : ℝ)| := by
      change ‖((g.coeff 0 : ℝ) : ℂ)‖ = |(g.coeff 0 : ℝ)|
      rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hud_mem : ∃ yK : K, (yK : ℝ) = u ^ d := by
    rcases abs_cases (g.coeff 0 : ℝ) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact ⟨g.coeff 0, by linarith⟩
    · exact ⟨-g.coeff 0, by change -(g.coeff 0 : ℝ) = u ^ d; linarith⟩
  rcases hud_mem with ⟨yK, hyK⟩
  -- By Bezout on coprime d, p, deduce u ∈ K
  have hnotdvd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt (by omega) hd_lt
  have hcop_dp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnotdvd).symm
  have hbez_dp : (1 : ℤ) = (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p := by
    have := Nat.gcd_eq_gcd_ab d p
    rw [hcop_dp.gcd_eq_one] at this
    exact_mod_cast this
  set a : ℤ := Nat.gcdA d p
  set b : ℤ := Nat.gcdB d p
  set uK : K := yK ^ a * tK ^ b
  have huK : (uK : ℝ) = u := by
    have hmap : (uK : ℝ) = (yK : ℝ) ^ a * (tK : ℝ) ^ b := by
      change K.subtype (yK ^ a * tK ^ b) = _
      rw [map_mul, map_zpow₀, map_zpow₀]
      rfl
    rw [hmap, hyK]
    change (u ^ d) ^ a * t ^ b = u
    rw [← hup, ← zpow_natCast u d, ← zpow_natCast u p, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hu_ne, ← hbez_dp, zpow_one]
  -- Apply σ to uK^p = tK to get (σ uK : ℝ) = u⁻¹
  have huKp : uK ^ p = tK := by
    apply Subtype.ext
    change (uK : ℝ) ^ p = t
    rw [huK, hup]
  have hσ_uK_pow : (σ uK : ℝ) ^ p = (u⁻¹) ^ p := by
    have h1 : (σ uK) ^ p = tK⁻¹ := by
      rw [← map_pow, huKp, hσ_tK]
    have h2 : ((σ uK) ^ p : ℝ) = (tK⁻¹ : ℝ) := congrArg Subtype.val h1
    change (σ uK : ℝ) ^ p = t⁻¹ at h2
    rw [h2, ← hup, inv_pow]
  have hodd_p : Odd p := ⟨n, rfl⟩
  have hσ_uK : (σ uK : ℝ) = u⁻¹ := hodd_p.strictMono_pow.injective hσ_uK_pow
  -- Thus u + u⁻¹ = q ∈ ℚ
  rcases quadConj_add_mem_rat hc3 uK with ⟨q, hq⟩
  have hu_sum : u + u⁻¹ = (q : ℝ) := by
    rw [← hq]
    change u + u⁻¹ = (uK : ℝ) + (σ uK : ℝ)
    rw [huK, hσ_uK]
  -- Show q is integral over ℤ, hence an integer k
  set Pint : ℤ[X] := X ^ (4 * n + 2) - C c * X ^ (2 * n + 1) + 1
  have hPint_monic : Pint.Monic := by
    have hdeg1 : (C c * X ^ (2 * n + 1) : ℤ[X]).degree < (X ^ (4 * n + 2) : ℤ[X]).degree := by
      calc
        (C c * X ^ (2 * n + 1) : ℤ[X]).degree ≤ (C c).degree + (X ^ (2 * n + 1)).degree :=
          degree_mul_le _ _
        _ ≤ 0 + (2 * n + 1 : ℕ) := by
          gcongr
          · exact degree_C_le
          · rw [degree_X_pow]
        _ < (4 * n + 2 : ℕ) := by
          rw [zero_add]
          exact_mod_cast (show 2 * n + 1 < 4 * n + 2 by omega)
        _ = (X ^ (4 * n + 2) : ℤ[X]).degree := by rw [degree_X_pow]
    have hm1 : (X ^ (4 * n + 2) - C c * X ^ (2 * n + 1) : ℤ[X]).Monic :=
      (monic_X_pow (4 * n + 2)).sub_of_left hdeg1
    have hdeg2 : (1 : ℤ[X]).degree < (X ^ (4 * n + 2) - C c * X ^ (2 * n + 1) : ℤ[X]).degree := by
      rw [degree_sub_eq_left_of_degree_lt hdeg1, degree_one, degree_X_pow]
      exact_mod_cast (show 0 < 4 * n + 2 by omega)
    exact hm1.add_of_left hdeg2
  have hu_int : IsIntegral ℤ u := by
    refine ⟨Pint, hPint_monic, ?_⟩
    simp only [Pint, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    simp only [eq_intCast]
    have h4 : u ^ (4 * n + 2) = t ^ 2 := by
      have : 4 * n + 2 = p * 2 := by dsimp only [p]; omega
      rw [this, pow_mul, hup]
    rw [h4, show 2 * n + 1 = p from rfl, hup, ← ht_add_inv]
    have hmul : t⁻¹ * t = 1 := inv_mul_cancel₀ ht_pos.ne'
    linear_combination -hmul
  have hu_inv_int : IsIntegral ℤ u⁻¹ := by
    refine ⟨Pint, hPint_monic, ?_⟩
    simp only [Pint, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    simp only [eq_intCast]
    have h4 : (u⁻¹) ^ (4 * n + 2) = (t⁻¹) ^ 2 := by
      have : 4 * n + 2 = p * 2 := by dsimp only [p]; omega
      rw [this, pow_mul, inv_pow, hup]
    rw [h4, show 2 * n + 1 = p from rfl, inv_pow u p, hup, ← ht_add_inv]
    have hmul : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_pos.ne'
    linear_combination -hmul
  have hq_int_R : IsIntegral ℤ (algebraMap ℚ ℝ q) := by
    change IsIntegral ℤ (q : ℝ)
    rw [← hu_sum]
    exact hu_int.add hu_inv_int
  have hq_int : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp hq_int_R
  rcases IsIntegrallyClosed.isIntegral_iff.mp hq_int with ⟨k, hk⟩
  have hk_rat : (k : ℚ) = q := hk
  have hk_real : (k : ℝ) = u + u⁻¹ := by
    rw [hu_sum, ← hk_rat, Rat.cast_intCast]
  have hk_ge2 : 2 ≤ k := by
    have h2 : (2 : ℝ) < (k : ℝ) := by
      rw [hk_real]
      have : 0 < (u - 1) ^ 2 / u := by positivity
      have hdiff : u + u⁻¹ - 2 = (u - 1) ^ 2 / u := by
        field_simp [hu_ne]; ring
      linarith
    have h2z : (2 : ℤ) < k := by exact_mod_cast h2
    omega
  refine ⟨k, hk_ge2, ?_⟩
  apply Rat.cast_injective (α := ℝ)
  have hT_eval : ((T n k : ℚ) : ℝ) = TAlg n (u + u⁻¹) := by
    rw [← hk_real, ← Rat.cast_intCast k, ← TAlg_rat n k]
    exact (TAlg_map (R := ℝ) n (k : ℚ)).symm
  rw [hT_eval, T_real_add_inv n hu_ne, show 2 * n + 1 = p from rfl, inv_pow, hup, ht_add_inv,
    Rat.cast_intCast]

private theorem main_proof :
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℤ, 2 ≤ k → ¬ Irreducible (P n (T n k))) ∧
    (∀ n : ℕ, 1 ≤ n → (2 * n + 1).Prime → ∀ c : ℤ, 2 ≤ c →
      (¬ Irreducible (P n (c : ℚ)) ↔ ∃ k : ℤ, 2 ≤ k ∧ (c : ℚ) = T n k)) := by
  refine ⟨fun n hn k _ => not_irreducible_P_T n hn k, fun n hn hp c hc => ?_⟩
  constructor
  · exact converse_prime hn hp hc
  · rintro ⟨k, hk, hck⟩
    rw [hck]
    exact not_irreducible_P_T n hn k

end OEISA231123Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a231123.main := OEISA231123Proof.main_proof
