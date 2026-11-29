import OMAStatements.S_arxiv_2607_19411

open Polynomial Finset
open OMA.S_arxiv_2607_19411

namespace Arxiv260719411Proof

open Classical

/-! ## Part A: `hookChar` exact values, integer ratios, and positivity bounds -/

private def chi0 (n j : ℕ) : ℤ := ((n - 1).choose j : ℤ)

private noncomputable def chi2 (n j : ℕ) : ℤ :=
  (((X + 1 : ℤ[X]) ^ (n - 2) * (1 - X)).coeff j)

private noncomputable def chi3 (n j : ℕ) : ℤ :=
  (((X + 1 : ℤ[X]) ^ (n - 3) * (1 - X + X ^ 2)).coeff j)

private noncomputable def chi22 (n j : ℕ) : ℤ :=
  (((X + 1 : ℤ[X]) ^ (n - 3) * (1 - X) ^ 2).coeff j)

private noncomputable def chi4 (n j : ℕ) : ℤ :=
  (((X + 1 : ℤ[X]) ^ (n - 4) * (1 - X + X ^ 2 - X ^ 3)).coeff j)

private lemma coeff_X_add_one_pow (m j : ℕ) :
    ((X + 1 : ℤ[X]) ^ m).coeff j = (m.choose j : ℤ) := by
  rw [add_pow]
  simp only [one_pow, mul_one, finset_sum_coeff, coeff_X_pow_mul']
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    split_ifs with h
    · have : j - b ≠ 0 := by omega
      simp [this]
    · rfl
  · intro hj
    rw [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hj)]

private lemma divByMonic_mul_right (p q : ℤ[X]) (hq : q.Monic) :
    (p * q) /ₘ q = p := by
  rw [mul_comm, Polynomial.mul_divByMonic_cancel_left p hq]

private lemma monic_X_add_one : (X + 1 : ℤ[X]).Monic := by
  simpa using (Polynomial.monic_X_add_C (1 : ℤ))

private lemma hookChar_one {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    hookChar j (1 : Equiv.Perm (Fin n)) = chi0 n j := by
  unfold hookChar chi0
  simp only [Fintype.card_fin, Equiv.Perm.cycleType_one, Multiset.sum_zero, Nat.sub_zero,
    Multiset.map_zero, Multiset.prod_zero, mul_one]
  have hpow : (X + 1 : ℤ[X]) ^ n = (X + 1 : ℤ[X]) ^ (n - 1) * (X + 1 : ℤ[X]) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, divByMonic_mul_right _ _ monic_X_add_one, coeff_X_add_one_pow]

private lemma hookChar_cycleType_2 {n : ℕ} (hn : 2 ≤ n) (j : ℕ)
    {σ : Equiv.Perm (Fin n)} (hct : σ.cycleType = {2}) :
    hookChar j σ = chi2 n j := by
  unfold hookChar chi2
  rw [hct]
  simp only [Fintype.card_fin, Multiset.sum_singleton, Multiset.map_singleton,
    Multiset.prod_singleton]
  have hfac : (X + 1 : ℤ[X]) ^ (n - 2) * (1 - (-X) ^ 2) =
      ((X + 1 : ℤ[X]) ^ (n - 2) * (1 - X)) * (X + 1 : ℤ[X]) := by ring
  rw [hfac, divByMonic_mul_right _ _ monic_X_add_one]

private lemma hookChar_cycleType_3 {n : ℕ} (hn : 3 ≤ n) (j : ℕ)
    {σ : Equiv.Perm (Fin n)} (hct : σ.cycleType = {3}) :
    hookChar j σ = chi3 n j := by
  unfold hookChar chi3
  rw [hct]
  simp only [Fintype.card_fin, Multiset.sum_singleton, Multiset.map_singleton,
    Multiset.prod_singleton]
  have hfac : (X + 1 : ℤ[X]) ^ (n - 3) * (1 - (-X) ^ 3) =
      ((X + 1 : ℤ[X]) ^ (n - 3) * (1 - X + X ^ 2)) * (X + 1 : ℤ[X]) := by ring
  rw [hfac, divByMonic_mul_right _ _ monic_X_add_one]

private lemma hookChar_cycleType_22 {n : ℕ} (hn : 4 ≤ n) (j : ℕ)
    {σ : Equiv.Perm (Fin n)} (hct : σ.cycleType = {2, 2}) :
    hookChar j σ = chi22 n j := by
  unfold hookChar chi22
  rw [hct]
  have hsum : ({2, 2} : Multiset ℕ).sum = 4 := by decide
  have hprod : (Multiset.map (fun l => (1 : ℤ[X]) - (-X) ^ l) ({2, 2} : Multiset ℕ)).prod =
      (1 - (-X) ^ 2) * (1 - (-X) ^ 2) := by
    simp [Multiset.insert_eq_cons]
  rw [Fintype.card_fin, hsum, hprod]
  have hpow : (X + 1 : ℤ[X]) ^ (n - 3) = (X + 1 : ℤ[X]) ^ (n - 4) * (X + 1 : ℤ[X]) := by
    rw [← pow_succ]
    congr 1; omega
  have hfac : (X + 1 : ℤ[X]) ^ (n - 4) * ((1 - (-X) ^ 2) * (1 - (-X) ^ 2)) =
      ((X + 1 : ℤ[X]) ^ (n - 3) * (1 - X) ^ 2) * (X + 1 : ℤ[X]) := by
    rw [hpow]; ring
  rw [hfac, divByMonic_mul_right _ _ monic_X_add_one]

private lemma hookChar_cycleType_4 {n : ℕ} (hn : 4 ≤ n) (j : ℕ)
    {σ : Equiv.Perm (Fin n)} (hct : σ.cycleType = {4}) :
    hookChar j σ = chi4 n j := by
  unfold hookChar chi4
  rw [hct]
  simp only [Fintype.card_fin, Multiset.sum_singleton, Multiset.map_singleton,
    Multiset.prod_singleton]
  have hfac : (X + 1 : ℤ[X]) ^ (n - 4) * (1 - (-X) ^ 4) =
      ((X + 1 : ℤ[X]) ^ (n - 4) * (1 - X + X ^ 2 - X ^ 3)) * (X + 1 : ℤ[X]) := by ring
  rw [hfac, divByMonic_mul_right _ _ monic_X_add_one]

private lemma choose_succ_mul (m j : ℕ) :
    (m + 1) * m.choose j = (j + 1) * (m + 1).choose (j + 1) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ m ih =>
    cases j with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hm1 : (m + 1) * (m + 1).choose (k + 1) =
          (m + 1) * m.choose k + (m + 1) * m.choose (k + 1) := by
        rw [Nat.choose_succ_succ m k, mul_add]
      have h3 : (m + 2).choose (k + 2) = (m + 1).choose (k + 1) + (m + 1).choose (k + 2) :=
        Nat.choose_succ_succ (m + 1) (k + 1)
      change (m + 2) * (m + 1).choose (k + 1) = (k + 2) * (m + 2).choose (k + 2)
      rw [h3]
      linarith

-- Universal binomial shift identities (zero side conditions on m, j!)
private lemma choose_step_0 (m j : ℕ) :
    ((m : ℤ) + 1) * ((X + 1 : ℤ[X]) ^ m).coeff j =
      ((m : ℤ) + 1 - j) * ((X + 1 : ℤ[X]) ^ (m + 1)).coeff j := by
  rw [coeff_X_add_one_pow, coeff_X_add_one_pow]
  by_cases hle : j ≤ m
  · have hnat : (m + 1) * m.choose j = (m + 1 - j) * (m + 1).choose j := by
      calc (m + 1) * m.choose j
          = (m + 1).choose (j + 1) * (j + 1) := by rw [choose_succ_mul, mul_comm]
        _ = (m + 1).choose j * (m + 1 - j) := Nat.choose_succ_right_eq (m + 1) j
        _ = (m + 1 - j) * (m + 1).choose j := mul_comm _ _
    have hsub : ((m + 1 - j : ℕ) : ℤ) = (m : ℤ) + 1 - j := by omega
    have := congrArg (fun x : ℕ => (x : ℤ)) hnat
    push_cast at this
    rw [hsub] at this
    exact this
  · by_cases heq : j = m + 1
    · subst heq
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    · have hgt1 : m < j := by omega
      have hgt2 : m + 1 < j := by omega
      simp [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]

private lemma choose_step_1 (m j : ℕ) :
    ((m : ℤ) + 1) * ((X + 1 : ℤ[X]) ^ m * X).coeff j =
      (j : ℤ) * ((X + 1 : ℤ[X]) ^ (m + 1)).coeff j := by
  cases j with
  | zero => simp
  | succ k =>
    rw [coeff_mul_X, coeff_X_add_one_pow, coeff_X_add_one_pow]
    have hnat : (m + 1) * m.choose k = (k + 1) * (m + 1).choose (k + 1) := choose_succ_mul m k
    exact_mod_cast hnat

private lemma choose_step_2 (m j : ℕ) :
    ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((X + 1 : ℤ[X]) ^ m * X ^ 2).coeff j =
      (j : ℤ) * ((j : ℤ) - 1) * ((X + 1 : ℤ[X]) ^ (m + 2)).coeff j := by
  cases j with
  | zero => simp [pow_two]
  | succ k =>
    have hx : ((X + 1 : ℤ[X]) ^ m * X ^ 2).coeff (k + 1) =
        ((X + 1 : ℤ[X]) ^ m * X).coeff k := by
      rw [pow_two, ← mul_assoc, coeff_mul_X]
    rw [hx]
    calc ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((X + 1 : ℤ[X]) ^ m * X).coeff k
        = ((m : ℤ) + 2) * (((m : ℤ) + 1) * ((X + 1 : ℤ[X]) ^ m * X).coeff k) := by ring
      _ = ((m : ℤ) + 2) * ((k : ℤ) * ((X + 1 : ℤ[X]) ^ (m + 1)).coeff k) := by rw [choose_step_1]
      _ = (k : ℤ) * ((((m + 1 : ℕ) : ℤ) + 1) * ((X + 1 : ℤ[X]) ^ (m + 1) * X).coeff (k + 1)) := by
            rw [coeff_mul_X]; push_cast; ring
      _ = (k : ℤ) * (((k + 1 : ℕ) : ℤ) * ((X + 1 : ℤ[X]) ^ (m + 2)).coeff (k + 1)) := by
            rw [choose_step_1]
      _ = ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) * ((X + 1 : ℤ[X]) ^ (m + 2)).coeff (k + 1) := by
            push_cast; ring

private lemma choose_step_3 (m j : ℕ) :
    ((m : ℤ) + 3) * ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((X + 1 : ℤ[X]) ^ m * X ^ 3).coeff j =
      (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) * ((X + 1 : ℤ[X]) ^ (m + 3)).coeff j := by
  cases j with
  | zero => simp [pow_succ]
  | succ k =>
    have hx : ((X + 1 : ℤ[X]) ^ m * X ^ 3).coeff (k + 1) =
        ((X + 1 : ℤ[X]) ^ m * X ^ 2).coeff k := by
      rw [pow_succ, ← mul_assoc, coeff_mul_X]
    rw [hx]
    calc ((m : ℤ) + 3) * ((m : ℤ) + 2) * ((m : ℤ) + 1) * ((X + 1 : ℤ[X]) ^ m * X ^ 2).coeff k
        = ((m : ℤ) + 3) * (((m : ℤ) + 2) * ((m : ℤ) + 1) * ((X + 1 : ℤ[X]) ^ m * X ^ 2).coeff k) := by ring
      _ = ((m : ℤ) + 3) * ((k : ℤ) * ((k : ℤ) - 1) * ((X + 1 : ℤ[X]) ^ (m + 2)).coeff k) := by
            rw [choose_step_2]
      _ = (k : ℤ) * ((k : ℤ) - 1) *
            ((((m + 2 : ℕ) : ℤ) + 1) * ((X + 1 : ℤ[X]) ^ (m + 2) * X).coeff (k + 1)) := by
            rw [coeff_mul_X]; push_cast; ring
      _ = (k : ℤ) * ((k : ℤ) - 1) * (((k + 1 : ℕ) : ℤ) * ((X + 1 : ℤ[X]) ^ (m + 3)).coeff (k + 1)) := by
            rw [choose_step_1]
      _ = ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) * (((k + 1 : ℕ) : ℤ) - 2) *
            ((X + 1 : ℤ[X]) ^ (m + 3)).coeff (k + 1) := by
            push_cast; ring

private lemma chi0_pos {n j : ℕ} (hj : j ≤ n - 1) : 0 < chi0 n j := by
  unfold chi0
  exact_mod_cast Nat.choose_pos hj

private lemma chi2_ratio {n j : ℕ} (hn : 2 ≤ n) :
    ((n : ℤ) - 1) * chi2 n j = ((n : ℤ) - 1 - 2 * j) * chi0 n j := by
  unfold chi2 chi0
  have hsplit : (X + 1 : ℤ[X]) ^ (n - 2) * (1 - X) =
      (X + 1 : ℤ[X]) ^ (n - 2) - (X + 1 : ℤ[X]) ^ (n - 2) * X := by ring
  rw [hsplit, coeff_sub]
  have hm : n - 2 + 1 = n - 1 := by omega
  have h0 := choose_step_0 (n - 2) j
  have h1 := choose_step_1 (n - 2) j
  rw [hm] at h0 h1
  have hn1 : ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1 := by omega
  rw [hn1] at h0 h1
  have hc0 : ((X + 1 : ℤ[X]) ^ (n - 1)).coeff j = ((n - 1).choose j : ℤ) := coeff_X_add_one_pow _ _
  rw [hc0] at h0 h1
  linarith

private lemma chi3_ratio {n j : ℕ} (hn : 3 ≤ n) :
    ((n : ℤ) - 1) * ((n : ℤ) - 2) * chi3 n j =
      (((n : ℤ) - 1) * ((n : ℤ) - 2) - 3 * (j : ℤ) * ((n : ℤ) - 1 - j)) * chi0 n j := by
  unfold chi3 chi0
  have hsplit : (X + 1 : ℤ[X]) ^ (n - 3) * (1 - X + X ^ 2) =
      (X + 1 : ℤ[X]) ^ (n - 3) - (X + 1 : ℤ[X]) ^ (n - 3) * X +
      (X + 1 : ℤ[X]) ^ (n - 3) * X ^ 2 := by ring
  rw [hsplit, coeff_add, coeff_sub]
  have hm1 : n - 3 + 1 = n - 2 := by omega
  have hm2 : n - 3 + 2 = n - 1 := by omega
  have hm2' : n - 2 + 1 = n - 1 := by omega
  have ha0 := choose_step_0 (n - 3) j; rw [hm1] at ha0
  have ha0' := choose_step_0 (n - 2) j; rw [hm2'] at ha0'
  have hb1 := choose_step_1 (n - 3) j; rw [hm1] at hb1
  have hc2 := choose_step_2 (n - 3) j; rw [hm2] at hc2
  have hz1 : ((n - 3 : ℕ) : ℤ) + 1 = (n : ℤ) - 2 := by omega
  have hz2 : ((n - 3 : ℕ) : ℤ) + 2 = (n : ℤ) - 1 := by omega
  have hz3 : ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1 := by omega
  rw [hz1] at ha0 hb1
  rw [hz1, hz2] at hc2
  rw [hz3] at ha0'
  have hc0 : ((X + 1 : ℤ[X]) ^ (n - 1)).coeff j = ((n - 1).choose j : ℤ) := coeff_X_add_one_pow _ _
  rw [hc0] at ha0' hc2
  have hterm0 : ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((X + 1 : ℤ[X]) ^ (n - 3)).coeff j =
      ((n : ℤ) - 2 - j) * ((n : ℤ) - 1 - j) * ((n - 1).choose j : ℤ) := by
    calc ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((X + 1 : ℤ[X]) ^ (n - 3)).coeff j
        = ((n : ℤ) - 1) * (((n : ℤ) - 2) * ((X + 1 : ℤ[X]) ^ (n - 3)).coeff j) := by ring
      _ = ((n : ℤ) - 1) * (((n : ℤ) - 2 - j) * ((X + 1 : ℤ[X]) ^ (n - 2)).coeff j) := by rw [ha0]
      _ = ((n : ℤ) - 2 - j) * (((n : ℤ) - 1) * ((X + 1 : ℤ[X]) ^ (n - 2)).coeff j) := by ring
      _ = ((n : ℤ) - 2 - j) * (((n : ℤ) - 1 - j) * ((n - 1).choose j : ℤ)) := by rw [ha0']
      _ = _ := by ring
  have hterm1 : ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((X + 1 : ℤ[X]) ^ (n - 3) * X).coeff j =
      (j : ℤ) * ((n : ℤ) - 1 - j) * ((n - 1).choose j : ℤ) := by
    calc ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((X + 1 : ℤ[X]) ^ (n - 3) * X).coeff j
        = ((n : ℤ) - 1) * (((n : ℤ) - 2) * ((X + 1 : ℤ[X]) ^ (n - 3) * X).coeff j) := by ring
      _ = ((n : ℤ) - 1) * ((j : ℤ) * ((X + 1 : ℤ[X]) ^ (n - 2)).coeff j) := by rw [hb1]
      _ = (j : ℤ) * (((n : ℤ) - 1) * ((X + 1 : ℤ[X]) ^ (n - 2)).coeff j) := by ring
      _ = (j : ℤ) * (((n : ℤ) - 1 - j) * ((n - 1).choose j : ℤ)) := by rw [ha0']
      _ = _ := by ring
  linear_combination hterm0 - hterm1 + hc2

private lemma chi4_ratio {n j : ℕ} (hn : 4 ≤ n) :
    ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * chi4 n j =
      ((n : ℤ) - 1 - 2 * j) *
        ((((n : ℤ) - 1 - j) ^ 2 + (j : ℤ) ^ 2 - 3 * ((n : ℤ) - 1) + 2)) * chi0 n j := by
  unfold chi4 chi0
  have hsplit : (X + 1 : ℤ[X]) ^ (n - 4) * (1 - X + X ^ 2 - X ^ 3) =
      (X + 1 : ℤ[X]) ^ (n - 4) - (X + 1 : ℤ[X]) ^ (n - 4) * X +
      (X + 1 : ℤ[X]) ^ (n - 4) * X ^ 2 - (X + 1 : ℤ[X]) ^ (n - 4) * X ^ 3 := by ring
  rw [hsplit, coeff_sub, coeff_add, coeff_sub]
  have hm1 : n - 4 + 1 = n - 3 := by omega
  have hm2 : n - 4 + 2 = n - 2 := by omega
  have hm3 : n - 4 + 3 = n - 1 := by omega
  have hm1' : n - 3 + 1 = n - 2 := by omega
  have hm2' : n - 2 + 1 = n - 1 := by omega
  have s0_4 := choose_step_0 (n - 4) j; rw [hm1] at s0_4
  have s0_3 := choose_step_0 (n - 3) j; rw [hm1'] at s0_3
  have s0_2 := choose_step_0 (n - 2) j; rw [hm2'] at s0_2
  have s0_2' : ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1 := by omega
  have s0_2c : ((n : ℤ) - 1) * ((X + 1 : ℤ[X]) ^ (n - 2)).coeff j =
      ((n : ℤ) - 1 - j) * ((n - 1).choose j : ℤ) := by
    rw [← s0_2', s0_2, coeff_X_add_one_pow]
  have s1_4 := choose_step_1 (n - 4) j; rw [hm1] at s1_4
  have s2_4 := choose_step_2 (n - 4) j; rw [hm2] at s2_4
  have s3_4 := choose_step_3 (n - 4) j; rw [hm3, coeff_X_add_one_pow] at s3_4
  have hz3 : ((n - 4 : ℕ) : ℤ) + 1 = (n : ℤ) - 3 := by omega
  have hz2 : ((n - 4 : ℕ) : ℤ) + 2 = (n : ℤ) - 2 := by omega
  have hz1 : ((n - 4 : ℕ) : ℤ) + 3 = (n : ℤ) - 1 := by omega
  have hz2' : ((n - 3 : ℕ) : ℤ) + 1 = (n : ℤ) - 2 := by omega
  rw [hz3] at s0_4 s1_4
  rw [hz2, hz3] at s2_4
  rw [hz1, hz2, hz3] at s3_4
  rw [hz2'] at s0_3
  have ht0 : ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((X + 1 : ℤ[X]) ^ (n - 4)).coeff j =
      ((n : ℤ) - 3 - j) * ((n : ℤ) - 2 - j) * ((n : ℤ) - 1 - j) * ((n - 1).choose j : ℤ) := by
    calc _ = ((n : ℤ) - 1) * ((n : ℤ) - 2) * (((n : ℤ) - 3) * ((X + 1 : ℤ[X]) ^ (n - 4)).coeff j) := by ring
      _ = ((n : ℤ) - 3 - j) * ((n : ℤ) - 1) * (((n : ℤ) - 2) * ((X + 1 : ℤ[X]) ^ (n - 3)).coeff j) := by rw [s0_4]; ring
      _ = ((n : ℤ) - 3 - j) * ((n : ℤ) - 2 - j) * (((n : ℤ) - 1) * ((X + 1 : ℤ[X]) ^ (n - 2)).coeff j) := by rw [s0_3]; ring
      _ = _ := by rw [s0_2c]; ring
  have ht1 : ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((X + 1 : ℤ[X]) ^ (n - 4) * X).coeff j =
      (j : ℤ) * ((n : ℤ) - 2 - j) * ((n : ℤ) - 1 - j) * ((n - 1).choose j : ℤ) := by
    calc _ = ((n : ℤ) - 1) * ((n : ℤ) - 2) * (((n : ℤ) - 3) * ((X + 1 : ℤ[X]) ^ (n - 4) * X).coeff j) := by ring
      _ = (j : ℤ) * ((n : ℤ) - 1) * (((n : ℤ) - 2) * ((X + 1 : ℤ[X]) ^ (n - 3)).coeff j) := by rw [s1_4]; ring
      _ = (j : ℤ) * ((n : ℤ) - 2 - j) * (((n : ℤ) - 1) * ((X + 1 : ℤ[X]) ^ (n - 2)).coeff j) := by rw [s0_3]; ring
      _ = _ := by rw [s0_2c]; ring
  have ht2 : ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((X + 1 : ℤ[X]) ^ (n - 4) * X ^ 2).coeff j =
      (j : ℤ) * ((j : ℤ) - 1) * ((n : ℤ) - 1 - j) * ((n - 1).choose j : ℤ) := by
    calc _ = ((n : ℤ) - 1) * (((n : ℤ) - 2) * ((n : ℤ) - 3) * ((X + 1 : ℤ[X]) ^ (n - 4) * X ^ 2).coeff j) := by ring
      _ = (j : ℤ) * ((j : ℤ) - 1) * (((n : ℤ) - 1) * ((X + 1 : ℤ[X]) ^ (n - 2)).coeff j) := by rw [s2_4]; ring
      _ = _ := by rw [s0_2c]; ring
  linear_combination ht0 - ht1 + ht2 - s3_4

-- Three core algebraic bounds for n >= 8, j <= n - 1
private lemma chi3_bounds {n j : ℕ} (hn : 8 ≤ n) (hj : j ≤ n - 1) :
    chi0 n j ≤ 8 * chi3 n j ∧ chi3 n j ≤ chi0 n j := by
  have h0 : 0 < chi0 n j := chi0_pos hj
  have hr := chi3_ratio (by omega : 3 ≤ n) (j := j)
  set s : ℤ := (n : ℤ) - 1
  set b : ℤ := (j : ℤ)
  set a : ℤ := s - b
  have hs : 7 ≤ s := by omega
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have hpos : 0 < s * (s - 1) := mul_pos (by omega) (by omega)
  have hr' : s * (s - 1) * chi3 n j = (s * (s - 1) - 3 * b * a) * chi0 n j := by
    have h2 : (n : ℤ) - 2 = s - 1 := by omega
    rw [h2] at hr; exact hr
  constructor
  · have h1 : s * (s - 1) * chi0 n j ≤ s * (s - 1) * (8 * chi3 n j) := by
      have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
      have hkey : s * (s - 1) ≤ 8 * (s * (s - 1) - 3 * b * a) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hkey (le_of_lt h0)
      linarith
    exact le_of_mul_le_mul_left h1 hpos
  · have h2 : s * (s - 1) * chi3 n j ≤ s * (s - 1) * chi0 n j := by
      have hba : 0 ≤ 3 * b * a * chi0 n j := by positivity
      linarith
    exact le_of_mul_le_mul_left h2 hpos

private lemma chi3_eq_chi0_iff {n j : ℕ} (hn : 8 ≤ n) (hj : j ≤ n - 1) :
    chi3 n j = chi0 n j ↔ j = 0 ∨ j = n - 1 := by
  have h0 : 0 < chi0 n j := chi0_pos hj
  have hr := chi3_ratio (by omega : 3 ≤ n) (j := j)
  have hpos : (0 : ℤ) < ((n : ℤ) - 1) * ((n : ℤ) - 2) := mul_pos (by omega) (by omega)
  constructor
  · intro heq
    rw [heq] at hr
    have hprod : (j : ℤ) * ((n : ℤ) - 1 - j) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h1 | h2 <;> omega
  · rintro (rfl | rfl)
    · have heq : ((n : ℤ) - 1) * ((n : ℤ) - 2) * chi3 n 0 =
          ((n : ℤ) - 1) * ((n : ℤ) - 2) * chi0 n 0 := by simpa using hr
      exact mul_left_cancel₀ (ne_of_gt hpos) heq
    · have hz : ((n : ℤ) - 1 - ((n - 1 : ℕ) : ℤ)) = 0 := by omega
      rw [hz] at hr
      have heq : ((n : ℤ) - 1) * ((n : ℤ) - 2) * chi3 n (n - 1) =
          ((n : ℤ) - 1) * ((n : ℤ) - 2) * chi0 n (n - 1) := by linarith
      exact mul_left_cancel₀ (ne_of_gt hpos) heq

private lemma num1_pos (s d : ℤ) (hs : 7 ≤ s) :
    0 < s ^ 2 - 4 * s + 3 * d ^ 2 + d * (s - 1) := by
  have hsq : 0 ≤ (6 * d + s - 1) ^ 2 := sq_nonneg (6 * d + s - 1)
  nlinarith

private lemma num2_pos (s d : ℤ) (hs : 7 ≤ s) (hd_lo : -s ≤ d) :
    0 < s * (s - 2) * (s - 4) + 3 * (s - 2) * d ^ 2 + d * (2 * s ^ 2 - 9 * s + 6) + d ^ 3 := by
  by_cases hd0 : 0 ≤ d
  · have h1 : 0 < s * (s - 2) * (s - 4) := mul_pos (mul_pos (by omega) (by omega)) (by omega)
    have h2 : 0 ≤ 3 * (s - 2) * d ^ 2 := by nlinarith
    have h3 : 0 ≤ d * (2 * s ^ 2 - 9 * s + 6) := by nlinarith
    have h4 : 0 ≤ d ^ 3 := by positivity
    linarith
  · set t : ℤ := -d
    have ht0 : 0 < t := by omega
    have hts : t ≤ s := by omega
    have hcub : t ^ 3 ≤ s * t ^ 2 := by nlinarith
    have hge : s * (s - 2) * (s - 4) + (2 * s - 6) * t ^ 2 - (2 * s ^ 2 - 9 * s + 6) * t ≤
        s * (s - 2) * (s - 4) + 3 * (s - 2) * d ^ 2 + d * (2 * s ^ 2 - 9 * s + 6) + d ^ 3 := by
      have : d = -t := by omega
      rw [this]; nlinarith
    set A : ℤ := 2 * s - 6
    set B : ℤ := 2 * s ^ 2 - 9 * s + 6
    set C : ℤ := s * (s - 2) * (s - 4)
    have hA : 0 < A := by omega
    have hsq : 0 ≤ (2 * A * t - B) ^ 2 := sq_nonneg _
    set u : ℤ := s - 7
    have hu : 0 ≤ u := by omega
    have hdisc : 4 * A * C - B ^ 2 =
        1679 + 1554 * u + 523 * u ^ 2 + 76 * u ^ 3 + 4 * u ^ 4 := by
      dsimp [A, B, C, u]; ring
    have hdisc_pos : 0 < 4 * A * C - B ^ 2 := by rw [hdisc]; positivity
    have h4AC : 4 * A * (A * t ^ 2 - B * t + C) = (2 * A * t - B) ^ 2 + (4 * A * C - B ^ 2) := by
      ring
    have hprod_pos : 0 < 4 * A * (A * t ^ 2 - B * t + C) := by linarith
    have hquad_pos : 0 < A * t ^ 2 - B * t + C :=
      pos_of_mul_pos_right hprod_pos (by linarith)
    have hrew : s * (s - 2) * (s - 4) + (2 * s - 6) * t ^ 2 - (2 * s ^ 2 - 9 * s + 6) * t =
        A * t ^ 2 - B * t + C := by dsimp [A, B, C]; ring
    linarith

private lemma chi2_add_four_chi3_pos {n j : ℕ} (hn : 8 ≤ n) (hj : j ≤ n - 1) :
    0 < chi2 n j + 4 * chi3 n j := by
  have h0 : 0 < chi0 n j := chi0_pos hj
  have hr2 := chi2_ratio (by omega : 2 ≤ n) (j := j)
  have hr3 := chi3_ratio (by omega : 3 ≤ n) (j := j)
  set s : ℤ := (n : ℤ) - 1
  set d : ℤ := s - 2 * (j : ℤ)
  have hs : 7 ≤ s := by omega
  have hpos : 0 < s * (s - 1) := mul_pos (by omega) (by omega)
  have h2' : s * chi2 n j = d * chi0 n j := hr2
  have h3' : s * (s - 1) * chi3 n j = (s * (s - 1) - 3 * (j : ℤ) * (s - (j : ℤ))) * chi0 n j := by
    have h2 : (n : ℤ) - 2 = s - 1 := by omega
    rw [h2] at hr3; exact hr3
  have hmul : s * (s - 1) * (chi2 n j + 4 * chi3 n j) =
      (s ^ 2 - 4 * s + 3 * d ^ 2 + d * (s - 1)) * chi0 n j := by
    have h4ab : 4 * (j : ℤ) * (s - (j : ℤ)) = s ^ 2 - d ^ 2 := by dsimp [d]; ring
    linear_combination (s - 1) * h2' + 4 * h3' + (3 * chi0 n j) * h4ab
  have hnum := num1_pos s d hs
  exact pos_of_mul_pos_right (by rw [hmul]; exact mul_pos hnum h0) (le_of_lt hpos)

private lemma chi2_add_four_chi3_add_two_chi4_pos {n j : ℕ} (hn : 8 ≤ n) (hj : j ≤ n - 1) :
    0 < chi2 n j + 4 * chi3 n j + 2 * chi4 n j := by
  have h0 : 0 < chi0 n j := chi0_pos hj
  have hr2 := chi2_ratio (by omega : 2 ≤ n) (j := j)
  have hr3 := chi3_ratio (by omega : 3 ≤ n) (j := j)
  have hr4 := chi4_ratio (by omega : 4 ≤ n) (j := j)
  set s : ℤ := (n : ℤ) - 1
  set d : ℤ := s - 2 * (j : ℤ)
  have hs : 7 ≤ s := by omega
  have hd_lo : -s ≤ d := by omega
  have hpos : 0 < s * (s - 1) * (s - 2) := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have h2 : (n : ℤ) - 2 = s - 1 := by omega
  have h3 : (n : ℤ) - 3 = s - 2 := by omega
  have h2' : s * chi2 n j = d * chi0 n j := hr2
  have h3' : s * (s - 1) * chi3 n j = (s * (s - 1) - 3 * (j : ℤ) * (s - (j : ℤ))) * chi0 n j := by
    rw [h2] at hr3; exact hr3
  have h4' : s * (s - 1) * (s - 2) * chi4 n j =
      d * ((s - (j : ℤ)) ^ 2 + (j : ℤ) ^ 2 - 3 * s + 2) * chi0 n j := by
    rw [h2, h3] at hr4; exact hr4
  have hmul : s * (s - 1) * (s - 2) * (chi2 n j + 4 * chi3 n j + 2 * chi4 n j) =
      (s * (s - 2) * (s - 4) + 3 * (s - 2) * d ^ 2 + d * (2 * s ^ 2 - 9 * s + 6) + d ^ 3) * chi0 n j := by
    have h4ab : 4 * (j : ℤ) * (s - (j : ℤ)) = s ^ 2 - d ^ 2 := by dsimp [d]; ring
    have h2sq : 2 * ((s - (j : ℤ)) ^ 2 + (j : ℤ) ^ 2) = s ^ 2 + d ^ 2 := by dsimp [d]; ring
    linear_combination (s - 1) * (s - 2) * h2' + 4 * (s - 2) * h3' + 2 * h4' +
      (3 * (s - 2) * chi0 n j) * h4ab + (-d * chi0 n j) * h2sq
  have hnum := num2_pos s d hs hd_lo
  exact pos_of_mul_pos_right (by rw [hmul]; exact mul_pos hnum h0) (le_of_lt hpos)

/-! ## Part B.1: Newton's Identities for `∏ i ∈ T, (X - C (d i))` -/

private noncomputable def diagProd {α : Type*} (T : Finset α) (d : α → ℤ) : ℤ[X] :=
  ∏ i ∈ T, (X - C (d i))

private def psum {α : Type*} (T : Finset α) (d : α → ℤ) (r : ℕ) : ℤ :=
  ∑ i ∈ T, d i ^ r

private lemma diagProd_coeff_gt {α : Type*} [DecidableEq α] (T : Finset α) (d : α → ℤ) :
    ∀ k, T.card < k → (diagProd T d).coeff k = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [diagProd, prod_empty, card_empty] at hk ⊢
    rw [Polynomial.coeff_one, if_neg (by omega)]
  | @insert a s ha ih =>
    intro k hk
    rw [diagProd, prod_insert ha]
    change ((X - C (d a)) * diagProd s d).coeff k = 0
    rw [card_insert_of_notMem ha] at hk
    cases k with
    | zero => omega
    | succ k' =>
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]
      ring

private lemma diagProd_top_coeffs {α : Type*} [DecidableEq α] (T : Finset α) (d : α → ℤ) :
    (diagProd T d).coeff T.card = 1 ∧
    (1 ≤ T.card → (diagProd T d).coeff (T.card - 1) = - psum T d 1) ∧
    (2 ≤ T.card → 2 * (diagProd T d).coeff (T.card - 2) = psum T d 1 ^ 2 - psum T d 2) ∧
    (3 ≤ T.card → 6 * (diagProd T d).coeff (T.card - 3) =
      - psum T d 1 ^ 3 + 3 * psum T d 1 * psum T d 2 - 2 * psum T d 3) ∧
    (4 ≤ T.card → 24 * (diagProd T d).coeff (T.card - 4) =
      psum T d 1 ^ 4 - 6 * psum T d 1 ^ 2 * psum T d 2 + 3 * psum T d 2 ^ 2 +
      8 * psum T d 1 * psum T d 3 - 6 * psum T d 4) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨by simp [diagProd], by simp, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3, ih4⟩
    have hcard : (insert a s).card = s.card + 1 := card_insert_of_notMem ha
    have hmul : diagProd (insert a s) d = (X - C (d a)) * diagProd s d := by
      simp [diagProd, prod_insert ha]
    have hp1 : psum (insert a s) d 1 = d a + psum s d 1 := by
      simp [psum, sum_insert ha]
    have hp2 : psum (insert a s) d 2 = d a ^ 2 + psum s d 2 := by
      simp [psum, sum_insert ha]
    have hp3 : psum (insert a s) d 3 = d a ^ 3 + psum s d 3 := by
      simp [psum, sum_insert ha]
    have hp4 : psum (insert a s) d 4 = d a ^ 4 + psum s d 4 := by
      simp [psum, sum_insert ha]
    have hstep : ∀ m, (diagProd (insert a s) d).coeff (m + 1) =
        (diagProd s d).coeff m - d a * (diagProd s d).coeff (m + 1) := by
      intro m
      rw [hmul, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    have hstep0 : (diagProd (insert a s) d).coeff 0 = - d a * (diagProd s d).coeff 0 := by
      rw [hmul, sub_mul, coeff_sub, mul_comm X, coeff_mul_X_zero, coeff_C_mul]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hcard, hstep, ih0, diagProd_coeff_gt s d (s.card + 1) (Nat.lt_succ_self _)]
      ring
    · intro _
      rw [hcard, Nat.add_sub_cancel, hp1]
      cases hs : s.card with
      | zero =>
        have hse : s = ∅ := card_eq_zero.mp hs
        subst hse
        rw [hstep0]
        simp [diagProd, psum]
      | succ m =>
        rw [hs] at ih0
        rw [hstep, ih0]
        have h1 := ih1 (by omega)
        rw [hs, Nat.add_sub_cancel] at h1
        rw [h1]
        ring
    · intro h2
      rw [hcard, hp1, hp2]
      have hs1 : 1 ≤ s.card := by omega
      have hidx : s.card + 1 - 2 = s.card - 1 := by omega
      rw [hidx]
      cases hs : s.card with
      | zero => omega
      | succ m =>
        cases hm : m with
        | zero =>
          -- s.card = 1
          have h1 := ih1 (by omega)
          rw [hs, hm] at h1
          simp only [Nat.reduceSub, Nat.add_sub_cancel] at h1 ⊢
          rw [hstep0, h1]
          have hsc : s.card = 1 := by omega
          rcases Finset.card_eq_one.mp hsc with ⟨b, rfl⟩
          simp [psum]; ring
        | succ m' =>
          have h1 := ih1 (by omega)
          have h2' := ih2 (by omega)
          rw [hs, hm] at h1 h2'
          simp only [Nat.add_sub_cancel] at h1 ⊢
          have hsub2 : m' + 1 + 1 - 2 = m' := by omega
          rw [hsub2] at h2'
          rw [hstep, h1]
          linarith
    · intro h3
      rw [hcard, hp1, hp2, hp3]
      have hidx : s.card + 1 - 3 = s.card - 2 := by omega
      rw [hidx]
      by_cases hs2 : s.card = 2
      · have h2' := ih2 (by omega)
        rw [hs2] at h2' ⊢
        simp only [Nat.sub_self] at h2' ⊢
        rw [hstep0]
        rcases Finset.card_eq_two.mp hs2 with ⟨b, c, hbc, rfl⟩
        have hprod : (diagProd {b, c} d).coeff 0 = d b * d c := by
          have : diagProd {b, c} d = (X - C (d b)) * (X - C (d c)) := by
            simp [diagProd, prod_pair hbc]
          rw [this, coeff_zero_eq_eval_zero]
          simp
        rw [hprod]
        simp [psum, sum_pair hbc]; ring
      · have hs3 : 3 ≤ s.card := by omega
        have h2' := ih2 (by omega)
        have h3' := ih3 hs3
        have hsub2 : s.card - 2 = (s.card - 3) + 1 := by omega
        rw [hsub2] at h2' ⊢
        rw [hstep]
        linear_combination h3' - 3 * d a * h2'
    · intro h4
      rw [hcard, hp1, hp2, hp3, hp4]
      have hidx : s.card + 1 - 4 = s.card - 3 := by omega
      rw [hidx]
      by_cases hs3 : s.card = 3
      · rw [hs3]; simp only [Nat.sub_self]
        rw [hstep0]
        rcases Finset.card_eq_three.mp hs3 with ⟨b, c, e, hbc, hbe, hce, rfl⟩
        have hprod : (diagProd {b, c, e} d).coeff 0 = - (d b * d c * d e) := by
          have : diagProd {b, c, e} d = (X - C (d b)) * ((X - C (d c)) * (X - C (d e))) := by
            simp [diagProd, prod_insert, hbc, hbe, hce]
          rw [this]
          simp [coeff_zero_eq_eval_zero]; ring
        rw [hprod]
        simp [psum, sum_insert, hbc, hbe, hce]; ring
      · have hs4 : 4 ≤ s.card := by omega
        have h3' := ih3 (by omega)
        have h4' := ih4 hs4
        have hsub3 : s.card - 3 = (s.card - 4) + 1 := by omega
        rw [hsub3] at h3' ⊢
        rw [hstep]
        linear_combination h4' - 4 * d a * h3'

private noncomputable def gDeg {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : ℤ :=
  (H.degree v : ℤ)

private noncomputable def gP {n : ℕ} (H : SimpleGraph (Fin n)) (r : ℕ) : ℤ :=
  ∑ v : Fin n, gDeg H v ^ r

private noncomputable def gM2 {n : ℕ} (H : SimpleGraph (Fin n)) : ℤ :=
  ∑ u : Fin n, ∑ v : Fin n, if H.Adj u v then gDeg H u * gDeg H v else 0

private noncomputable def gK3 {n : ℕ} (H : SimpleGraph (Fin n)) : ℤ :=
  ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
    if H.Adj u v ∧ H.Adj v w ∧ H.Adj w u then (1 : ℤ) else 0

private noncomputable def gT1 {n : ℕ} (H : SimpleGraph (Fin n)) : ℤ :=
  ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
    if H.Adj u v ∧ H.Adj v w ∧ H.Adj w u then gDeg H u + gDeg H v + gDeg H w else 0

private noncomputable def gCN {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) : ℤ :=
  ∑ w : Fin n, if H.Adj u w ∧ H.Adj v w then (1 : ℤ) else 0

private noncomputable def gC4 {n : ℕ} (H : SimpleGraph (Fin n)) : ℤ :=
  ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then gCN H u v * (gCN H u v - 1) else 0

private noncomputable def ind {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) : ℤ :=
  if F.Adj u v then 1 else 0

private lemma ind_symm {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) :
    ind F u v = ind F v u := by
  simp only [ind, F.adj_comm]

private lemma ind_self {n : ℕ} (F : SimpleGraph (Fin n)) (u : Fin n) :
    ind F u u = 0 := by
  simp [ind]

private lemma ind_sq {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) :
    ind F u v ^ 2 = ind F u v := by
  unfold ind; split_ifs <;> norm_num

private lemma sum_ind_eq_gDeg {n : ℕ} (F : SimpleGraph (Fin n)) (u : Fin n) :
    ∑ v : Fin n, ind F u v = gDeg F u := by
  unfold ind gDeg
  rw [Finset.sum_boole, SimpleGraph.degree]
  congr 2
  ext v
  simp [SimpleGraph.mem_neighborFinset]

private lemma gDeg_compl {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 1 ≤ n) (v : Fin n) :
    gDeg Fᶜ v = ((n : ℤ) - 1) - gDeg F v := by
  rw [← sum_ind_eq_gDeg, ← sum_ind_eq_gDeg]
  have hpt : ∀ w : Fin n, ind Fᶜ v w = (1 : ℤ) - (if v = w then 1 else 0) - ind F v w := by
    intro w; unfold ind
    by_cases hvw : v = w
    · subst hvw; simp
    · by_cases ha : F.Adj v w <;> simp [SimpleGraph.compl_adj, hvw, ha]
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

private lemma gP_compl_1 {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    gP Fᶜ 1 = (n : ℤ) * ((n : ℤ) - 1) - gP F 1 := by
  unfold gP
  simp only [pow_one, gDeg_compl F hn, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  ring

private lemma gP_compl_2 {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    gP Fᶜ 2 = (n : ℤ) * ((n : ℤ) - 1) ^ 2 - 2 * ((n : ℤ) - 1) * gP F 1 + gP F 2 := by
  unfold gP
  have h : ∀ v : Fin n, gDeg Fᶜ v ^ 2 =
      ((n : ℤ) - 1) ^ 2 - 2 * ((n : ℤ) - 1) * gDeg F v + gDeg F v ^ 2 := by
    intro v; rw [gDeg_compl F hn]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, pow_one]

private lemma gP_compl_3 {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    gP Fᶜ 3 = (n : ℤ) * ((n : ℤ) - 1) ^ 3 - 3 * ((n : ℤ) - 1) ^ 2 * gP F 1 +
      3 * ((n : ℤ) - 1) * gP F 2 - gP F 3 := by
  unfold gP
  have h : ∀ v : Fin n, gDeg Fᶜ v ^ 3 =
      ((n : ℤ) - 1) ^ 3 - 3 * ((n : ℤ) - 1) ^ 2 * gDeg F v +
      3 * ((n : ℤ) - 1) * gDeg F v ^ 2 - gDeg F v ^ 3 := by
    intro v; rw [gDeg_compl F hn]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, pow_one]

private lemma gP_compl_4 {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    gP Fᶜ 4 = (n : ℤ) * ((n : ℤ) - 1) ^ 4 - 4 * ((n : ℤ) - 1) ^ 3 * gP F 1 +
      6 * ((n : ℤ) - 1) ^ 2 * gP F 2 - 4 * ((n : ℤ) - 1) * gP F 3 + gP F 4 := by
  unfold gP
  have h : ∀ v : Fin n, gDeg Fᶜ v ^ 4 =
      ((n : ℤ) - 1) ^ 4 - 4 * ((n : ℤ) - 1) ^ 3 * gDeg F v +
      6 * ((n : ℤ) - 1) ^ 2 * gDeg F v ^ 2 - 4 * ((n : ℤ) - 1) * gDeg F v ^ 3 + gDeg F v ^ 4 := by
    intro v; rw [gDeg_compl F hn]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, pow_one]

private lemma gM2_compl {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    gM2 Fᶜ = gP Fᶜ 1 ^ 2 - gP Fᶜ 2 -
      (((n : ℤ) - 1) ^ 2 * gP F 1 - 2 * ((n : ℤ) - 1) * gP F 2 + gM2 F) := by
  have hsplit : ∀ u v : Fin n,
      (if Fᶜ.Adj u v then gDeg Fᶜ u * gDeg Fᶜ v else 0) =
      gDeg Fᶜ u * gDeg Fᶜ v - (if u = v then gDeg Fᶜ u * gDeg Fᶜ v else 0) -
      (if F.Adj u v then gDeg Fᶜ u * gDeg Fᶜ v else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : F.Adj u v
      · simp [SimpleGraph.compl_adj, huv, hadj]
      · simp [SimpleGraph.compl_adj, huv, hadj]
  have h1 : gM2 Fᶜ = gP Fᶜ 1 ^ 2 - gP Fᶜ 2 -
      ∑ u : Fin n, ∑ v : Fin n, if F.Adj u v then gDeg Fᶜ u * gDeg Fᶜ v else 0 := by
    have hrew : gM2 Fᶜ = ∑ u : Fin n, ∑ v : Fin n,
        (gDeg Fᶜ u * gDeg Fᶜ v - (if u = v then gDeg Fᶜ u * gDeg Fᶜ v else 0) -
         (if F.Adj u v then gDeg Fᶜ u * gDeg Fᶜ v else 0)) := by
      unfold gM2
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      convert hsplit u v
    rw [hrew]
    unfold gP
    simp only [Finset.sum_sub_distrib, pow_one, pow_two]
    have ha : ∑ u : Fin n, ∑ v : Fin n, gDeg Fᶜ u * gDeg Fᶜ v =
        (∑ u : Fin n, gDeg Fᶜ u) * (∑ v : Fin n, gDeg Fᶜ v) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    have hb : ∑ u : Fin n, ∑ v : Fin n, (if u = v then gDeg Fᶜ u * gDeg Fᶜ v else 0) =
        ∑ u : Fin n, gDeg Fᶜ u * gDeg Fᶜ u := by
      congr 1; ext u; simp
    rw [ha, hb]
  rw [h1]
  congr 1
  have hterm : ∀ u v : Fin n,
      (if F.Adj u v then gDeg Fᶜ u * gDeg Fᶜ v else 0) =
      ((n : ℤ) - 1) ^ 2 * ind F u v - ((n : ℤ) - 1) * (ind F u v * gDeg F u) -
      ((n : ℤ) - 1) * (ind F u v * gDeg F v) +
      (if F.Adj u v then gDeg F u * gDeg F v else 0) := by
    intro u v
    unfold ind
    by_cases hadj : F.Adj u v
    · simp only [hadj, ↓reduceIte, gDeg_compl F hn]; ring
    · simp [hadj]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have s1 : ∑ u : Fin n, ∑ v : Fin n, ind F u v = gP F 1 := by
    simp only [sum_ind_eq_gDeg, gP, pow_one]
  have s2 : ∑ u : Fin n, ∑ v : Fin n, ind F u v * gDeg F u = gP F 2 := by
    simp only [← Finset.sum_mul, sum_ind_eq_gDeg, gP, pow_two]
  have s3 : ∑ u : Fin n, ∑ v : Fin n, ind F u v * gDeg F v = gP F 2 := by
    rw [Finset.sum_comm]
    simp only [ind_symm, ← Finset.sum_mul, sum_ind_eq_gDeg, gP, pow_two]
  rw [s1, s2, s3]
  unfold gM2
  ring

private lemma sum_ind_mul_ind {n : ℕ} (F : SimpleGraph (Fin n)) (u : Fin n) :
    ∑ v : Fin n, ind F u v * (∑ w : Fin n, ind F v w) =
      ∑ v : Fin n, ind F u v * gDeg F v := by
  congr 1; ext v; rw [sum_ind_eq_gDeg]

private lemma sum_uv_ind_deg_deg {n : ℕ} (F : SimpleGraph (Fin n)) :
    ∑ u : Fin n, ∑ v : Fin n, ind F u v * gDeg F u * gDeg F v = gM2 F := by
  unfold gM2 ind
  congr 1; ext u; congr 1; ext v
  split_ifs <;> ring

private lemma gK3_compl {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 2 ≤ n) :
    gK3 Fᶜ = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) -
      3 * ((n : ℤ) - 2) * gP F 1 + 3 * (gP F 2 - gP F 1) - gK3 F := by
  -- Express gK3 Fᶜ as sum over distinct triples (u, v, w) of (1 - a_uv)(1 - a_vw)(1 - a_wu)
  have hterm : ∀ u v w : Fin n,
      (if Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u then (1 : ℤ) else 0) =
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then
        (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u)
      else 0 := by
    intro u v w
    unfold ind
    by_cases h1 : u ≠ v <;> by_cases h2 : v ≠ w <;> by_cases h3 : w ≠ u
    · simp only [SimpleGraph.compl_adj, h1, h2, h3, true_and, and_true, ↓reduceIte]
      by_cases a1 : F.Adj u v <;> by_cases a2 : F.Adj v w <;> by_cases a3 : F.Adj w u <;>
        simp [a1, a2, a3]
    all_goals simp [SimpleGraph.compl_adj, h1, h2, h3]
  have hexp : ∀ u v w : Fin n,
      (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) =
      1 - ind F u v - ind F v w - ind F w u +
      ind F u v * ind F v w + ind F v w * ind F w u + ind F w u * ind F u v -
      ind F u v * ind F v w * ind F w u := by intro u v w; ring
  have hsum_dist : ∀ f : Fin n → Fin n → Fin n → ℤ,
      (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if u ≠ v ∧ v ≠ w ∧ w ≠ u then f u v w else 0) =
      ∑ u : Fin n, ∑ v ∈ univ.erase u, ∑ w ∈ (univ.erase u).erase v, f u v w := by
    intro f
    congr 1; ext u
    calc ∑ v : Fin n, ∑ w : Fin n, (if u ≠ v ∧ v ≠ w ∧ w ≠ u then f u v w else 0)
        = ∑ v ∈ univ.erase u, ∑ w : Fin n, (if v ≠ w ∧ w ≠ u then f u v w else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ (univ.erase u))]
            · apply Finset.sum_congr rfl; intro v hv
              have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
              congr 1; ext w; simp [huv]
            · intro v _ hv
              have heq : v = u := by simpa using hv
              subst heq; simp
      _ = ∑ v ∈ univ.erase u, ∑ w ∈ (univ.erase u).erase v, f u v w := by
            congr 1; ext v
            rw [← Finset.sum_subset (Finset.subset_univ ((univ.erase u).erase v))]
            · apply Finset.sum_congr rfl; intro w hw
              have h1' : w ≠ v := (Finset.mem_erase.mp hw).1
              have h2' : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
              simp [h1'.symm, h2']
            · intro w _ hw
              have hne : w = v ∨ w = u := by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hw
                by_cases h : w = v
                · exact Or.inl h
                · exact Or.inr (hw h)
              rcases hne with rfl | rfl <;> simp
  -- Evaluate each of the 8 sums over distinct (u, v, w)!
  have s_one : (∑ u : Fin n, ∑ v ∈ univ.erase u, ∑ _w ∈ (univ.erase u).erase v, (1 : ℤ)) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    have hcard : ∀ u : Fin n, ∀ v ∈ univ.erase u,
        ((univ.erase u).erase v).card = n - 2 := by
      intro u v hv
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (mem_univ u), Finset.card_fin]
      omega
    have hc1 : ∀ u : Fin n, (univ.erase u).card = n - 1 := by
      intro u; rw [Finset.card_erase_of_mem (mem_univ u), Finset.card_fin]
    have hstep : ∑ u : Fin n, ∑ v ∈ univ.erase u, ∑ _w ∈ (univ.erase u).erase v, (1 : ℤ) =
        ∑ u : Fin n, ∑ v ∈ univ.erase u, ((n : ℤ) - 2) := by
      congr 1; ext u; apply Finset.sum_congr rfl; intro v hv
      rw [Finset.sum_const, hcard u v hv, nsmul_eq_mul, mul_one]; omega
    rw [hstep]
    simp only [Finset.sum_const, hc1, nsmul_eq_mul, Finset.card_fin]
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [this]; ring
  have s_a12 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v else 0) = ((n : ℤ) - 2) * gP F 1 := by
    rw [hsum_dist]
    have hinner : ∀ u : Fin n, ∀ v ∈ univ.erase u,
        (∑ _w ∈ (univ.erase u).erase v, ind F u v) = ((n : ℤ) - 2) * ind F u v := by
      intro u v hv
      rw [Finset.sum_const, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (mem_univ u),
        Finset.card_fin, nsmul_eq_mul]
      have : ((n - 1 - 1 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      rw [this]
    calc ∑ u : Fin n, ∑ v ∈ univ.erase u, ∑ _w ∈ (univ.erase u).erase v, ind F u v
        = ∑ u : Fin n, ∑ v ∈ univ.erase u, ((n : ℤ) - 2) * ind F u v := by
            congr 1; ext u; exact Finset.sum_congr rfl (hinner u)
      _ = ((n : ℤ) - 2) * ∑ u : Fin n, ∑ v ∈ univ.erase u, ind F u v := by
            simp only [← Finset.mul_sum]
      _ = ((n : ℤ) - 2) * gP F 1 := by
            congr 1; unfold gP
            congr 1; ext u
            rw [← sum_ind_eq_gDeg, pow_one, Finset.sum_erase_eq_sub (mem_univ u), ind_self, sub_zero]
  -- By cyclic symmetry of (u, v, w), s_a23 = s_a31 = s_a12!
  have s_a23 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w else 0) = ((n : ℤ) - 2) * gP F 1 := by
    rw [← s_a12]
    calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w else 0)
        = ∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n, (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w else 0) := by
            rw [Finset.sum_comm]; congr 1; ext v; rw [Finset.sum_comm]
      _ = _ := by
            congr 1; ext v; congr 1; ext w; congr 1; ext u
            by_cases h1 : v ≠ w <;> by_cases h2 : w ≠ u <;> by_cases h3 : u ≠ v <;> simp [h1, h2, h3]
  have s_a31 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F w u else 0) = ((n : ℤ) - 2) * gP F 1 := by
    rw [← s_a12]
    calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F w u else 0)
        = ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F w u else 0) := by
            conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = _ := by
            congr 1; ext w; congr 1; ext u; congr 1; ext v
            by_cases h1 : w ≠ u <;> by_cases h2 : u ≠ v <;> by_cases h3 : v ≠ w <;> simp [h1, h2, h3]
  -- Pair products: ind u v * ind v w over distinct (u, v, w) = ∑_v d(v)*(d(v)-1) = gP F 2 - gP F 1!
  have s_p12 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F v w else 0) = gP F 2 - gP F 1 := by
    -- Note ind u v * ind v w is already 0 if u = v or v = w! Only need w ≠ u!
    have hdrop : ∀ u v w : Fin n,
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F v w else 0) =
        ind F u v * ind F v w - (if w = u then ind F u v * ind F v w else 0) := by
      intro u v w
      by_cases hwu : w = u
      · subst hwu; simp
      · by_cases huv : u = v
        · subst huv; simp [ind_self]
        · by_cases hvw : v = w
          · subst hvw; simp [ind_self]
          · simp [huv, hvw, hwu]
    simp only [hdrop, Finset.sum_sub_distrib]
    have ha : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ind F u v * ind F v w) = gP F 2 := by
      rw [Finset.sum_comm]
      calc ∑ v : Fin n, ∑ u : Fin n, ∑ w : Fin n, ind F u v * ind F v w
          = ∑ v : Fin n, (∑ u : Fin n, ind F v u) * (∑ w : Fin n, ind F v w) := by
              congr 1; ext v
              simp only [ind_symm F _ v, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = gP F 2 := by simp only [sum_ind_eq_gDeg, gP, pow_two]
    have hb : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if w = u then ind F u v * ind F v w else 0) =
        gP F 1 := by
      have h1 : ∀ u v : Fin n, (∑ w : Fin n, if w = u then ind F u v * ind F v w else 0) = ind F u v := by
        intro u v; simp [ind_symm F v u, ← pow_two, ind_sq]
      simp only [h1, sum_ind_eq_gDeg, gP, pow_one]
    rw [ha, hb]
  have s_p23 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w * ind F w u else 0) = gP F 2 - gP F 1 := by
    rw [← s_p12]
    calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w * ind F w u else 0)
        = ∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n, (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w * ind F w u else 0) := by
            rw [Finset.sum_comm]; congr 1; ext v; rw [Finset.sum_comm]
      _ = _ := by
            congr 1; ext v; congr 1; ext w; congr 1; ext u
            by_cases h1 : v ≠ w <;> by_cases h2 : w ≠ u <;> by_cases h3 : u ≠ v <;> simp [h1, h2, h3]
  have s_p31 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F w u * ind F u v else 0) = gP F 2 - gP F 1 := by
    rw [← s_p12]
    calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F w u * ind F u v else 0)
        = ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F w u * ind F u v else 0) := by
            conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = _ := by
            congr 1; ext w; congr 1; ext u; congr 1; ext v
            by_cases h1 : w ≠ u <;> by_cases h2 : u ≠ v <;> by_cases h3 : v ≠ w <;> simp [h1, h2, h3]
  have s_k3 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F v w * ind F w u else 0) = gK3 F := by
    unfold gK3 ind
    congr 1; ext u; congr 1; ext v; congr 1; ext w
    by_cases a1 : F.Adj u v <;> by_cases a2 : F.Adj v w <;> by_cases a3 : F.Adj w u
    · simp [a1, a2, a3, F.ne_of_adj a1, F.ne_of_adj a2, F.ne_of_adj a3]
    all_goals simp [a1, a2, a3]
  have hrew : gK3 Fᶜ = ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then
        (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u)
      else 0 := by
    unfold gK3
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => ?_
    convert hterm u v w
  rw [hrew]
  simp only [hexp]
  have hsplit_ite : ∀ (P : Prop) [Decidable P] (a b c d e f g h : ℤ),
      (if P then a - b - c - d + e + f + g - h else 0) =
      (if P then a else 0) - (if P then b else 0) - (if P then c else 0) - (if P then d else 0) +
      (if P then e else 0) + (if P then f else 0) + (if P then g else 0) - (if P then h else 0) := by
    intro P _ a b c d e f g h; split_ifs <;> ring
  simp only [hsplit_ite, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum_dist (fun _ _ _ => 1), s_one, s_a12, s_a23, s_a31, s_p12, s_p23, s_p31, s_k3]
  ring

private lemma gT1_compl {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 2 ≤ n) :
    gT1 Fᶜ = 3 * ((n : ℤ) - 1) * gK3 Fᶜ -
      3 * (((n : ℤ) - 1) * ((n : ℤ) - 2) * gP F 1 - 2 * ((n : ℤ) - 2) * gP F 2 -
        (gP F 1 ^ 2 - 2 * gP F 2) + (gP F 3 - gP F 2) + 2 * (gM2 F - gP F 2)) + gT1 F := by
  -- Step 1: gT1 Fᶜ = 3*(n-1)*gK3 Fᶜ - ∑_{distinct u,v,w} (1-a_uv)(1-a_vw)(1-a_wu) * (d_u + d_v + d_w)
  -- By symmetry, ∑ ... (d_u + d_v + d_w) = 3 * ∑ ... d_u
  have h1 : gT1 Fᶜ = 3 * ((n : ℤ) - 1) * gK3 Fᶜ -
      3 * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if u ≠ v ∧ v ≠ w ∧ w ≠ u then
          (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F u
        else 0 := by
    have hpt : ∀ u v w : Fin n,
        (if Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u then gDeg Fᶜ u + gDeg Fᶜ v + gDeg Fᶜ w else 0) =
        3 * ((n : ℤ) - 1) * (if Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u then (1 : ℤ) else 0) -
        ((if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F u else 0) +
         (if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F v else 0) +
         (if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F w else 0)) := by
      intro u v w
      unfold ind
      by_cases hne : u ≠ v ∧ v ≠ w ∧ w ≠ u
      · rcases hne with ⟨h1', h2', h3'⟩
        by_cases a1 : F.Adj u v <;> by_cases a2 : F.Adj v w <;> by_cases a3 : F.Adj w u
        all_goals (simp [SimpleGraph.compl_adj, h1', h2', h3', a1, a2, a3, gDeg_compl F (by omega : 1 ≤ n)]; try ring)
      · have hnot : ¬ (Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u) := by
          intro ⟨ha, hb, hc⟩
          exact hne ⟨Fᶜ.ne_of_adj ha, Fᶜ.ne_of_adj hb, Fᶜ.ne_of_adj hc⟩
        simp only [hne, hnot, ↓reduceIte]; ring
    have hsym_v :
        (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F u else 0 := by
      calc (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
              if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F v else 0)
          = ∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n,
              if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F v else 0 := by
              rw [Finset.sum_comm]; congr 1; ext v; rw [Finset.sum_comm]
        _ = _ := by
              congr 1; ext v; congr 1; ext w; congr 1; ext u
              by_cases h1' : v = w
              · subst h1'; simp
              · by_cases h2' : w = u
                · subst h2'; simp
                · by_cases h3' : u = v
                  · subst h3'; simp
                  · simp only [ne_eq, h1', h2', h3', not_false_eq_true, and_self, ↓reduceIte]; ring
    have hsym_w :
        (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F w else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F u else 0 := by
      calc (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
              if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F w else 0)
          = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n,
              if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F w else 0 := by
              congr 1; ext u; exact Finset.sum_comm
        _ = ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n,
              if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F w else 0 :=
              Finset.sum_comm
        _ = _ := by
              congr 1; ext w; congr 1; ext u; congr 1; ext v
              by_cases h1' : w = u
              · subst h1'; simp
              · by_cases h2' : u = v
                · subst h2'; simp
                · by_cases h3' : v = w
                  · subst h3'; simp
                  · simp only [ne_eq, h1', h2', h3', not_false_eq_true, and_self, ↓reduceIte]; ring
    have hrew : gT1 Fᶜ = ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        (3 * ((n : ℤ) - 1) * (if Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u then (1 : ℤ) else 0) -
        ((if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F u else 0) +
         (if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F v else 0) +
         (if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F w else 0))) := by
      unfold gT1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => ?_
      convert hpt u v w
    rw [hrew]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hk3_eq : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u then (1 : ℤ) else 0) = gK3 Fᶜ := by
      unfold gK3
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => ?_
      convert rfl
    rw [hk3_eq, hsym_v, hsym_w]; ring
  rw [h1]
  -- Evaluate the 8 terms of ∑_{distinct u,v,w} (1-a_uv)(1-a_vw)(1-a_wu)*d_u!
  have hsum_dist : ∀ f : Fin n → Fin n → Fin n → ℤ,
      (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if u ≠ v ∧ v ≠ w ∧ w ≠ u then f u v w else 0) =
      ∑ u : Fin n, ∑ v ∈ univ.erase u, ∑ w ∈ (univ.erase u).erase v, f u v w := by
    intro f
    congr 1; ext u
    calc ∑ v : Fin n, ∑ w : Fin n, (if u ≠ v ∧ v ≠ w ∧ w ≠ u then f u v w else 0)
        = ∑ v ∈ univ.erase u, ∑ w : Fin n, (if v ≠ w ∧ w ≠ u then f u v w else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ (univ.erase u))]
            · apply Finset.sum_congr rfl; intro v hv
              have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
              congr 1; ext w; simp [huv]
            · intro v _ hv; have heq : v = u := by simpa using hv
              subst heq; simp
      _ = ∑ v ∈ univ.erase u, ∑ w ∈ (univ.erase u).erase v, f u v w := by
            congr 1; ext v
            rw [← Finset.sum_subset (Finset.subset_univ ((univ.erase u).erase v))]
            · apply Finset.sum_congr rfl; intro w hw
              have h1' : w ≠ v := (Finset.mem_erase.mp hw).1
              have h2' : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
              simp [h1'.symm, h2']
            · intro w _ hw
              have hne : w = v ∨ w = u := by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hw
                by_cases h : w = v; exact Or.inl h; exact Or.inr (hw h)
              rcases hne with rfl | rfl <;> simp
  have t_1 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then gDeg F u else 0) = ((n : ℤ) - 1) * ((n : ℤ) - 2) * gP F 1 := by
    rw [hsum_dist]
    have hinner : ∀ u : Fin n,
        (∑ v ∈ univ.erase u, ∑ _w ∈ (univ.erase u).erase v, gDeg F u) =
        ((n : ℤ) - 1) * ((n : ℤ) - 2) * gDeg F u := by
      intro u
      have h2 : ∀ v ∈ univ.erase u, (∑ _w ∈ (univ.erase u).erase v, gDeg F u) = ((n : ℤ) - 2) * gDeg F u := by
        intro v hv
        rw [Finset.sum_const, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (mem_univ u),
          Finset.card_fin, nsmul_eq_mul]
        have : ((n - 1 - 1 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
        rw [this]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (mem_univ u),
        Finset.card_fin, nsmul_eq_mul]
      have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [this]; ring
    simp only [hinner, ← Finset.mul_sum, gP, pow_one]
  have t_uv : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * gDeg F u else 0) = ((n : ℤ) - 2) * gP F 2 := by
    rw [hsum_dist]
    have h2 : ∀ u : Fin n, ∀ v ∈ univ.erase u,
        (∑ _w ∈ (univ.erase u).erase v, ind F u v * gDeg F u) = ((n : ℤ) - 2) * (ind F u v * gDeg F u) := by
      intro u v hv
      rw [Finset.sum_const, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (mem_univ u),
        Finset.card_fin, nsmul_eq_mul]
      have : ((n - 1 - 1 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      rw [this]
    calc ∑ u : Fin n, ∑ v ∈ univ.erase u, ∑ _w ∈ (univ.erase u).erase v, ind F u v * gDeg F u
        = ∑ u : Fin n, ∑ v ∈ univ.erase u, ((n : ℤ) - 2) * (ind F u v * gDeg F u) := by
            congr 1; ext u; exact Finset.sum_congr rfl (h2 u)
      _ = ((n : ℤ) - 2) * ∑ u : Fin n, ∑ v ∈ univ.erase u, ind F u v * gDeg F u := by
            simp only [← Finset.mul_sum]
      _ = ((n : ℤ) - 2) * gP F 2 := by
            congr 1; unfold gP
            congr 1; ext u
            rw [Finset.sum_erase_eq_sub (mem_univ u), ind_self, zero_mul, sub_zero,
              ← Finset.sum_mul, sum_ind_eq_gDeg, pow_two]
  have t_wu : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F w u * gDeg F u else 0) = ((n : ℤ) - 2) * gP F 2 := by
    rw [← t_uv]
    congr 1; ext u; rw [Finset.sum_comm]
    congr 1; ext v; congr 1; ext w
    by_cases h1' : u = w
    · subst h1'; simp
    · by_cases h2' : w = v
      · subst h2'; simp
      · by_cases h3' : v = u
        · subst h3'; simp
        · simp [h1', h2', h3', Ne.symm h1', Ne.symm h2', Ne.symm h3', ind_symm]
  have t_vw : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w * gDeg F u else 0) = gP F 1 ^ 2 - 2 * gP F 2 := by
    have hdrop : ∀ u v w : Fin n,
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w * gDeg F u else 0) =
        ind F v w * gDeg F u - (if v = u then ind F v w * gDeg F u else 0) -
        (if w = u then ind F v w * gDeg F u else 0) := by
      intro u v w
      by_cases hvu : v = u
      · subst hvu; by_cases hwu : w = v
        · subst hwu; simp [ind_self]
        · simp [hwu]
      · by_cases hwu : w = u
        · subst hwu; simp [hvu]
        · by_cases hvw : v = w
          · subst hvw; simp [ind_self]
          · simp [hvu, Ne.symm hvu, hvw, hwu]
    simp only [hdrop, Finset.sum_sub_distrib]
    have ha : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ind F v w * gDeg F u) = gP F 1 ^ 2 := by
      calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ind F v w * gDeg F u
          = ∑ u : Fin n, (∑ v : Fin n, ∑ w : Fin n, ind F v w) * gDeg F u := by
              congr 1; ext u; simp only [← Finset.sum_mul]
        _ = (∑ v : Fin n, ∑ w : Fin n, ind F v w) * (∑ u : Fin n, gDeg F u) := by
              rw [← Finset.mul_sum]
        _ = gP F 1 ^ 2 := by simp only [sum_ind_eq_gDeg, gP, pow_one, pow_two]
    have hb : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if v = u then ind F v w * gDeg F u else 0) = gP F 2 := by
      calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if v = u then ind F v w * gDeg F u else 0)
          = ∑ u : Fin n, ∑ w : Fin n, ind F u w * gDeg F u := by
              congr 1; ext u; rw [Finset.sum_comm]; congr 1; ext w; simp
        _ = gP F 2 := by simp only [← Finset.sum_mul, sum_ind_eq_gDeg, gP, pow_two]
    have hc : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if w = u then ind F v w * gDeg F u else 0) = gP F 2 := by
      calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if w = u then ind F v w * gDeg F u else 0)
          = ∑ u : Fin n, ∑ v : Fin n, ind F v u * gDeg F u := by
              congr 1; ext u; congr 1; ext v; simp
        _ = gP F 2 := by simp only [ind_symm F _ _, ← Finset.sum_mul, sum_ind_eq_gDeg, gP, pow_two]
    rw [ha, hb, hc]; ring
  have t_uv_wu : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F w u * gDeg F u else 0) = gP F 3 - gP F 2 := by
    have hdrop : ∀ u v w : Fin n,
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F w u * gDeg F u else 0) =
        ind F u v * ind F w u * gDeg F u - (if v = w then ind F u v * ind F w u * gDeg F u else 0) := by
      intro u v w
      by_cases hvw : v = w
      · subst hvw; simp
      · by_cases huv : u = v
        · subst huv; simp [ind_self]
        · by_cases hwu : w = u
          · subst hwu; simp [ind_self]
          · simp [huv, hvw, hwu]
    simp only [hdrop, Finset.sum_sub_distrib]
    have ha : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ind F u v * ind F w u * gDeg F u) = gP F 3 := by
      calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ind F u v * ind F w u * gDeg F u
          = ∑ u : Fin n, (∑ v : Fin n, ind F u v) * (∑ w : Fin n, ind F u w) * gDeg F u := by
              congr 1; ext u
              simp only [ind_symm F _ u, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = gP F 3 := by
              unfold gP; congr 1; ext u; simp only [sum_ind_eq_gDeg]; ring
    have hb : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if v = w then ind F u v * ind F w u * gDeg F u else 0) = gP F 2 := by
      have h1' : ∀ u v : Fin n, (∑ w : Fin n, if v = w then ind F u v * ind F w u * gDeg F u else 0) =
          ind F u v * gDeg F u := by
        intro u v; simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte, ind_symm F v u]
        rw [← pow_two, ind_sq]
      simp only [h1', ← Finset.sum_mul, sum_ind_eq_gDeg, gP, pow_two]
    rw [ha, hb]
  have t_uv_vw : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F v w * gDeg F u else 0) = gM2 F - gP F 2 := by
    have hdrop : ∀ u v w : Fin n,
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F v w * gDeg F u else 0) =
        ind F u v * ind F v w * gDeg F u - (if w = u then ind F u v * ind F v w * gDeg F u else 0) := by
      intro u v w
      by_cases hwu : w = u
      · subst hwu; simp
      · by_cases huv : u = v
        · subst huv; simp [ind_self]
        · by_cases hvw : v = w
          · subst hvw; simp [ind_self]
          · simp [huv, hvw, hwu]
    simp only [hdrop, Finset.sum_sub_distrib]
    have ha : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ind F u v * ind F v w * gDeg F u) = gM2 F := by
      calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ind F u v * ind F v w * gDeg F u
          = ∑ u : Fin n, ∑ v : Fin n, ind F u v * gDeg F u * (∑ w : Fin n, ind F v w) := by
              congr 1; ext u; congr 1; ext v
              rw [Finset.mul_sum]; congr 1; ext w; ring
        _ = gM2 F := by simp only [sum_ind_eq_gDeg, sum_uv_ind_deg_deg]
    have hb : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if w = u then ind F u v * ind F v w * gDeg F u else 0) = gP F 2 := by
      have h1' : ∀ u v : Fin n, (∑ w : Fin n, if w = u then ind F u v * ind F v w * gDeg F u else 0) =
          ind F u v * gDeg F u := by
        intro u v; simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte, ind_symm F v u]
        rw [← pow_two, ind_sq]
      simp only [h1', ← Finset.sum_mul, sum_ind_eq_gDeg, gP, pow_two]
    rw [ha, hb]
  have t_vw_wu : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w * ind F w u * gDeg F u else 0) = gM2 F - gP F 2 := by
    rw [← t_uv_vw]
    congr 1; ext u; rw [Finset.sum_comm]
    congr 1; ext v; congr 1; ext w
    by_cases h1' : u = w
    · subst h1'; simp
    · by_cases h2' : w = v
      · subst h2'; simp
      · by_cases h3' : v = u
        · subst h3'; simp
        · simp [h1', h2', h3', Ne.symm h1', Ne.symm h2', Ne.symm h3', ind_symm, mul_comm]
  have t_tri : 3 * (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F v w * ind F w u * gDeg F u else 0) = gT1 F := by
    have htri_sym : ∀ f : Fin n → Fin n → Fin n → ℤ,
        (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F v w * ind F w u * gDeg F u else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then gDeg F u else 0 := by
      intro _
      congr 1; ext u; congr 1; ext v; congr 1; ext w
      unfold ind
      by_cases a1 : F.Adj u v <;> by_cases a2 : F.Adj v w <;> by_cases a3 : F.Adj w u
      · simp [a1, a2, a3, F.ne_of_adj a1, F.ne_of_adj a2, F.ne_of_adj a3]
      all_goals simp [a1, a2, a3]
    rw [htri_sym (fun _ _ _ => 0)]
    unfold gT1
    have hv : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then gDeg F v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then gDeg F u else 0 := by
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
      congr 1; ext v; congr 1; ext w; congr 1; ext u
      by_cases a1 : F.Adj v w <;> by_cases a2 : F.Adj w u <;> by_cases a3 : F.Adj u v <;> simp [a1, a2, a3]
    have hw : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then gDeg F w else 0) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then gDeg F u else 0 := by
      conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      congr 1; ext w; congr 1; ext u; congr 1; ext v
      by_cases a1 : F.Adj w u <;> by_cases a2 : F.Adj u v <;> by_cases a3 : F.Adj v w <;> simp [a1, a2, a3]
    have hsp : ∀ u v w : Fin n,
        (if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then gDeg F u + gDeg F v + gDeg F w else 0) =
        (if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then gDeg F u else 0) +
        (if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then gDeg F v else 0) +
        (if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then gDeg F w else 0) := by
      intro u v w; split_ifs <;> ring
    simp only [hsp, Finset.sum_add_distrib]
    rw [hv, hw]; ring
  have hexp : ∀ u v w : Fin n,
      (if u ≠ v ∧ v ≠ w ∧ w ≠ u then (1 - ind F u v) * (1 - ind F v w) * (1 - ind F w u) * gDeg F u else 0) =
      (if u ≠ v ∧ v ≠ w ∧ w ≠ u then gDeg F u else 0) -
      (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * gDeg F u else 0) -
      (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w * gDeg F u else 0) -
      (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F w u * gDeg F u else 0) +
      (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F v w * gDeg F u else 0) +
      (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F v w * ind F w u * gDeg F u else 0) +
      (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F w u * gDeg F u else 0) -
      (if u ≠ v ∧ v ≠ w ∧ w ≠ u then ind F u v * ind F v w * ind F w u * gDeg F u else 0) := by
    intro u v w; split_ifs <;> ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [t_1, t_uv, t_vw, t_wu, t_uv_vw, t_vw_wu, t_uv_wu]
  linarith

private lemma gCN_compl {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    gCN Fᶜ u v = ((n : ℤ) - 2) - gDeg F u - gDeg F v + 2 * ind F u v + gCN F u v := by
  have hterm : ∀ w : Fin n,
      (if Fᶜ.Adj u w ∧ Fᶜ.Adj v w then (1 : ℤ) else 0) =
      if w ≠ u ∧ w ≠ v then (1 - ind F u w) * (1 - ind F v w) else 0 := by
    intro w
    unfold ind
    by_cases hwu : w = u
    · subst hwu; simp
    · by_cases hwv : w = v
      · subst hwv; simp
      · by_cases a1 : F.Adj u w <;> by_cases a2 : F.Adj v w
        all_goals simp [SimpleGraph.compl_adj, hwu, hwv, Ne.symm hwu, Ne.symm hwv, a1, a2]
  have hsum_er : ∀ f : Fin n → ℤ,
      (∑ w : Fin n, if w ≠ u ∧ w ≠ v then f w else 0) =
      ∑ w ∈ (univ.erase u).erase v, f w := by
    intro f
    rw [← Finset.sum_subset (Finset.subset_univ ((univ.erase u).erase v))]
    · apply Finset.sum_congr rfl; intro w hw
      have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
      have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp [h1, h2]
    · intro w _ hw
      have h : w = v ∨ w = u := by
        simp only [Finset.mem_erase, mem_univ, and_true, not_and, not_not] at hw
        by_cases hv : w = v; exact Or.inl hv; exact Or.inr (hw hv)
      rcases h with rfl | rfl <;> simp
  have hrew : gCN Fᶜ u v = ∑ w : Fin n,
      if w ≠ u ∧ w ≠ v then (1 - ind F u w) * (1 - ind F v w) else 0 := by
    unfold gCN
    refine Finset.sum_congr rfl fun w _ => ?_
    convert hterm w
  rw [hrew]
  have hexp : ∀ w : Fin n,
      (if w ≠ u ∧ w ≠ v then (1 - ind F u w) * (1 - ind F v w) else 0) =
      (if w ≠ u ∧ w ≠ v then (1 : ℤ) else 0) -
      (if w ≠ u ∧ w ≠ v then ind F u w else 0) -
      (if w ≠ u ∧ w ≠ v then ind F v w else 0) +
      (if w ≠ u ∧ w ≠ v then ind F u w * ind F v w else 0) := by
    intro w; split_ifs <;> ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_er]
  have hv_mem : v ∈ univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, mem_univ v⟩
  have h1 : (∑ _w ∈ (univ.erase u).erase v, (1 : ℤ)) = (n : ℤ) - 2 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (mem_univ u),
      Finset.card_fin, nsmul_eq_mul, mul_one]; omega
  have h2 : (∑ w ∈ (univ.erase u).erase v, ind F u w) = gDeg F u - ind F u v := by
    rw [Finset.sum_erase_eq_sub hv_mem, Finset.sum_erase_eq_sub (mem_univ u), ind_self,
      sum_ind_eq_gDeg, sub_zero]
  have h3 : (∑ w ∈ (univ.erase u).erase v, ind F v w) = gDeg F v - ind F u v := by
    rw [Finset.sum_erase_eq_sub hv_mem, Finset.sum_erase_eq_sub (mem_univ u), ind_self,
      sum_ind_eq_gDeg, ind_symm F v u]; ring
  have h4 : (∑ w ∈ (univ.erase u).erase v, ind F u w * ind F v w) = gCN F u v := by
    rw [Finset.sum_erase_eq_sub hv_mem, Finset.sum_erase_eq_sub (mem_univ u),
      ind_self, ind_self, zero_mul, mul_zero, sub_zero, sub_zero]
    unfold gCN
    congr 1; ext w; unfold ind
    by_cases a1 : F.Adj u w <;> by_cases a2 : F.Adj v w <;> simp [a1, a2]
  rw [h1, h2, h3, h4]; ring

private lemma gC4_compl {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 2 ≤ n) :
    gC4 Fᶜ = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) -
      (2 * ((n : ℤ) - 2) - 1) * (2 * ((n : ℤ) - 1) * gP F 1 - 2 * gP F 1 - (gP F 2 - gP F 1)) +
      (2 * ((n : ℤ) - 2) * gP F 2 + 2 * gP F 1 ^ 2 + 4 * gP F 1 + (gC4 F + gP F 2 - gP F 1) -
        8 * gP F 2 - 4 * (gM2 F - gP F 2) + 4 * gK3 F) := by
  set A : ℤ := (n : ℤ) - 2
  set x : Fin n → Fin n → ℤ := fun u v => gDeg F u + gDeg F v - 2 * ind F u v - gCN F u v
  have hstep : gC4 Fᶜ =
      (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then A * (A - 1) else 0) -
      (2 * A - 1) * (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then x u v else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then x u v ^ 2 else 0) := by
    unfold gC4
    have hpt : ∀ u v : Fin n,
        (if u ≠ v then gCN Fᶜ u v * (gCN Fᶜ u v - 1) else 0) =
        (if u ≠ v then A * (A - 1) else 0) -
        (2 * A - 1) * (if u ≠ v then x u v else 0) +
        (if u ≠ v then x u v ^ 2 else 0) := by
      intro u v
      by_cases huv : u ≠ v
      · rw [if_pos huv, if_pos huv, if_pos huv, if_pos huv, gCN_compl F hn huv]
        dsimp [A, x]; ring
      · simp [huv]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hstep]
  -- Evaluate the 3 sums over u ≠ v
  have s_const : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then A * (A - 1) else 0) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
    have h1 : ∀ u : Fin n, (∑ v : Fin n, if u ≠ v then A * (A - 1) else 0) =
        ((n : ℤ) - 1) * (A * (A - 1)) := by
      intro u
      have : (∑ v : Fin n, if u ≠ v then A * (A - 1) else 0) =
          (∑ v : Fin n, A * (A - 1)) - A * (A - 1) := by
        have hp : ∀ v : Fin n, (if u ≠ v then A * (A - 1) else 0) =
            A * (A - 1) - (if u = v then A * (A - 1) else 0) := by
          intro v; by_cases h : u = v <;> simp [h]
        simp only [hp, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
      rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    simp only [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [A]; ring
  -- Helper sums over u ≠ v
  have s_d : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then gDeg F u + gDeg F v else 0) =
      2 * ((n : ℤ) - 1) * gP F 1 := by
    have hp : ∀ u v : Fin n, (if u ≠ v then gDeg F u + gDeg F v else 0) =
        gDeg F u + gDeg F v - (if u = v then gDeg F u + gDeg F v else 0) := by
      intro u v; by_cases h : u = v <;> simp [h]
    simp only [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]; unfold gP; simp only [pow_one]; ring
  have s_a : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then ind F u v else 0) = gP F 1 := by
    have hp : ∀ u v : Fin n, (if u ≠ v then ind F u v else 0) = ind F u v := by
      intro u v; by_cases h : u = v; subst h; simp [ind_self]; simp [h]
    simp only [hp, sum_ind_eq_gDeg, gP, pow_one]
  have s_cn : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then gCN F u v else 0) = gP F 2 - gP F 1 := by
    have h1 : ∀ u v : Fin n, gCN F u v = ∑ w : Fin n, ind F u w * ind F v w := by
      intro u v; unfold gCN ind; congr 1; ext w
      by_cases a1 : F.Adj u w <;> by_cases a2 : F.Adj v w <;> simp [a1, a2]
    have hp : ∀ u v : Fin n, (if u ≠ v then gCN F u v else 0) =
        gCN F u v - (if u = v then gCN F u v else 0) := by
      intro u v; by_cases h : u = v <;> simp [h]
    simp only [hp, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
    simp only [h1]
    have ha : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ind F u w * ind F v w) = gP F 2 := by
      calc ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ind F u w * ind F v w
          = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, ind F u w * ind F v w := by
              congr 1; ext u; rw [Finset.sum_comm]
        _ = ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n, ind F u w * ind F v w := Finset.sum_comm
        _ = ∑ w : Fin n, (∑ u : Fin n, ind F w u) * (∑ v : Fin n, ind F w v) := by
              congr 1; ext w; simp only [ind_symm F _ w, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = gP F 2 := by simp only [sum_ind_eq_gDeg, gP, pow_two]
    have hb : (∑ u : Fin n, ∑ w : Fin n, ind F u w * ind F u w) = gP F 1 := by
      have : ∀ u w : Fin n, ind F u w * ind F u w = ind F u w := fun u w => by rw [← pow_two, ind_sq]
      simp only [this, sum_ind_eq_gDeg, gP, pow_one]
    rw [ha, hb]
  have s_x : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then x u v else 0) =
      2 * ((n : ℤ) - 1) * gP F 1 - 2 * gP F 1 - (gP F 2 - gP F 1) := by
    have hp : ∀ u v : Fin n, (if u ≠ v then x u v else 0) =
        (if u ≠ v then gDeg F u + gDeg F v else 0) -
        2 * (if u ≠ v then ind F u v else 0) -
        (if u ≠ v then gCN F u v else 0) := by
      intro u v; dsimp [x]; split_ifs <;> ring
    simp only [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, s_d, s_a, s_cn]
  -- Now evaluate ∑_{u ≠ v} x(u, v)^2 term by term!
  have s_d2 : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (gDeg F u + gDeg F v) ^ 2 else 0) =
      2 * ((n : ℤ) - 2) * gP F 2 + 2 * gP F 1 ^ 2 := by
    have hp : ∀ u v : Fin n, (if u ≠ v then (gDeg F u + gDeg F v) ^ 2 else 0) =
        (gDeg F u ^ 2 + gDeg F v ^ 2 + 2 * (gDeg F u * gDeg F v)) -
        (if u = v then 4 * gDeg F u ^ 2 else 0) := by
      intro u v; by_cases h : u = v; subst h; simp; ring; simp [h]; ring
    simp only [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      mem_univ, ↓reduceIte, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h3 : (∑ u : Fin n, gDeg F u * ∑ v : Fin n, gDeg F v) = gP F 1 ^ 2 := by
      rw [← Finset.sum_mul]; unfold gP; simp only [pow_one, pow_two]
    rw [h3]; unfold gP; ring
  have s_a2 : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then ind F u v ^ 2 else 0) = gP F 1 := by
    simp only [ind_sq, s_a]
  have s_cn2 : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then gCN F u v ^ 2 else 0) =
      gC4 F + gP F 2 - gP F 1 := by
    have hp : ∀ u v : Fin n, (if u ≠ v then gCN F u v ^ 2 else 0) =
        (if u ≠ v then gCN F u v * (gCN F u v - 1) else 0) + (if u ≠ v then gCN F u v else 0) := by
      intro u v; split_ifs <;> ring
    simp only [hp, Finset.sum_add_distrib]
    change gC4 F + _ = _; rw [s_cn]; ring
  have s_da : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (gDeg F u + gDeg F v) * ind F u v else 0) =
      2 * gP F 2 := by
    have hp : ∀ u v : Fin n, (if u ≠ v then (gDeg F u + gDeg F v) * ind F u v else 0) =
        gDeg F u * ind F u v + gDeg F v * ind F u v := by
      intro u v; by_cases h : u = v; subst h; simp [ind_self]; simp [h]; ring
    simp only [hp, Finset.sum_add_distrib]
    have ha : (∑ u : Fin n, ∑ v : Fin n, gDeg F u * ind F u v) = gP F 2 := by
      simp only [← Finset.mul_sum, sum_ind_eq_gDeg, gP, pow_two]
    have hb : (∑ u : Fin n, ∑ v : Fin n, gDeg F v * ind F u v) = gP F 2 := by
      rw [Finset.sum_comm]; simp only [ind_symm F _ _, ← Finset.mul_sum, sum_ind_eq_gDeg, gP, pow_two]
    rw [ha, hb]; ring
  have s_dcn : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (gDeg F u + gDeg F v) * gCN F u v else 0) =
      2 * (gM2 F - gP F 2) := by
    have hcn_eq : ∀ u v : Fin n, gCN F u v = ∑ w : Fin n, ind F u w * ind F v w := by
      intro u v; unfold gCN ind; congr 1; ext w
      by_cases a1 : F.Adj u w <;> by_cases a2 : F.Adj v w <;> simp [a1, a2]
    have hsym : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then gDeg F v * gCN F u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then gDeg F u * gCN F u v else 0 := by
      rw [Finset.sum_comm]
      congr 1; ext v; congr 1; ext u
      have : gCN F u v = gCN F v u := by simp only [hcn_eq, mul_comm]
      by_cases h : v ≠ u <;> simp [h, ne_comm, this]
    have hsplit : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (gDeg F u + gDeg F v) * gCN F u v else 0) =
        2 * (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then gDeg F u * gCN F u v else 0) := by
      have hp : ∀ u v : Fin n, (if u ≠ v then (gDeg F u + gDeg F v) * gCN F u v else 0) =
          (if u ≠ v then gDeg F u * gCN F u v else 0) + (if u ≠ v then gDeg F v * gCN F u v else 0) := by
        intro u v; split_ifs <;> ring
      simp only [hp, Finset.sum_add_distrib, hsym]; ring
    rw [hsplit]
    congr 1
    have hp : ∀ u v : Fin n, (if u ≠ v then gDeg F u * gCN F u v else 0) =
        gDeg F u * gCN F u v - (if u = v then gDeg F u * gCN F u v else 0) := by
      intro u v; by_cases h : u = v <;> simp [h]
    simp only [hp, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
    simp only [hcn_eq]
    have ha : (∑ u : Fin n, ∑ v : Fin n, gDeg F u * ∑ w : Fin n, ind F u w * ind F v w) = gM2 F := by
      calc ∑ u : Fin n, ∑ v : Fin n, gDeg F u * ∑ w : Fin n, ind F u w * ind F v w
          = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, gDeg F u * (ind F u w * ind F v w) := by
              congr 1; ext u
              simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        _ = ∑ u : Fin n, ∑ w : Fin n, ind F u w * gDeg F u * (∑ v : Fin n, ind F w v) := by
              congr 1; ext u; congr 1; ext w
              rw [Finset.mul_sum]; congr 1; ext v; rw [ind_symm F v w]; ring
        _ = gM2 F := by simp only [sum_ind_eq_gDeg, sum_uv_ind_deg_deg]
    have hb : (∑ u : Fin n, gDeg F u * ∑ w : Fin n, ind F u w * ind F u w) = gP F 2 := by
      have : ∀ u w : Fin n, ind F u w * ind F u w = ind F u w := fun u w => by rw [← pow_two, ind_sq]
      simp only [this, sum_ind_eq_gDeg, gP, pow_two]
    rw [ha, hb]
  have s_acn : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then ind F u v * gCN F u v else 0) = gK3 F := by
    have hcn_eq : ∀ u v : Fin n, gCN F u v = ∑ w : Fin n, ind F u w * ind F v w := by
      intro u v; unfold gCN ind; congr 1; ext w
      by_cases a1 : F.Adj u w <;> by_cases a2 : F.Adj v w <;> simp [a1, a2]
    have hp : ∀ u v : Fin n, (if u ≠ v then ind F u v * gCN F u v else 0) =
        ∑ w : Fin n, if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then (1 : ℤ) else 0 := by
      intro u v
      rw [hcn_eq, Finset.mul_sum]
      by_cases huv : u ≠ v
      · rw [if_pos huv]
        congr 1; ext w; unfold ind
        by_cases a1 : F.Adj u v <;> by_cases a2 : F.Adj v w <;> by_cases a3 : F.Adj w u
        all_goals simp [a1, a2, a3, F.adj_comm u w]
      · push Not at huv; subst huv; simp
    simp only [hp]; rfl
  have s_x2 : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then x u v ^ 2 else 0) =
      2 * ((n : ℤ) - 2) * gP F 2 + 2 * gP F 1 ^ 2 + 4 * gP F 1 + (gC4 F + gP F 2 - gP F 1) -
      8 * gP F 2 - 4 * (gM2 F - gP F 2) + 4 * gK3 F := by
    have hp : ∀ u v : Fin n, (if u ≠ v then x u v ^ 2 else 0) =
        (if u ≠ v then (gDeg F u + gDeg F v) ^ 2 else 0) +
        4 * (if u ≠ v then ind F u v ^ 2 else 0) +
        (if u ≠ v then gCN F u v ^ 2 else 0) -
        4 * (if u ≠ v then (gDeg F u + gDeg F v) * ind F u v else 0) -
        2 * (if u ≠ v then (gDeg F u + gDeg F v) * gCN F u v else 0) +
        4 * (if u ≠ v then ind F u v * gCN F u v else 0) := by
      intro u v; dsimp [x]; split_ifs <;> ring
    simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      s_d2, s_a2, s_cn2, s_da, s_dcn, s_acn]
    ring
  rw [s_const, s_x, s_x2]

private noncomputable def lapCharMat {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ[X] :=
  (X : ℤ[X]) • (1 : Matrix (Fin n) (Fin n) ℤ[X]) - (G.lapMatrix ℤ).map C

private lemma lapCharMat_diag {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    lapCharMat G i i = X - C (gDeg G i) := by
  simp [lapCharMat, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, gDeg]

private lemma lapCharMat_offdiag {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    lapCharMat G i j = if G.Adj i j then 1 else 0 := by
  simp only [lapCharMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte,
    smul_zero, Matrix.map_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix, Matrix.diagonal_apply_ne _ hij, zero_sub, Matrix.of_apply]
  split_ifs <;> simp

private def PermInGraph {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i ∈ σ.support, G.Adj i (σ i)

private lemma prod_lapCharMat_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (h : ¬ PermInGraph G σ) :
    (∏ i : Fin n, lapCharMat G i (σ i)) = 0 := by
  unfold PermInGraph at h
  push Not at h
  rcases h with ⟨i, hi, hnadj⟩
  have hne : i ≠ σ i := (Equiv.Perm.mem_support.mp hi).symm
  exact Finset.prod_eq_zero (mem_univ i) (by rw [lapCharMat_offdiag G hne, if_neg hnadj])

private lemma prod_lapCharMat_eq_diagProd {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (h : PermInGraph G σ) :
    (∏ i : Fin n, lapCharMat G i (σ i)) =
      ∏ i ∈ (univ \ σ.support), (X - C (gDeg G i)) := by
  have hpart : (univ : Finset (Fin n)) = σ.support ∪ (univ \ σ.support) := by
    ext i; simp [or_comm]
  have hdisj : Disjoint σ.support (univ \ σ.support) := Finset.disjoint_sdiff
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hdisj]
  have h1 : (∏ i ∈ σ.support, lapCharMat G i (σ i)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hne : i ≠ σ i := (Equiv.Perm.mem_support.mp hi).symm
    rw [lapCharMat_offdiag G hne, if_pos (h i hi)]
  have h2 : (∏ i ∈ univ \ σ.support, lapCharMat G i (σ i)) =
      ∏ i ∈ univ \ σ.support, (X - C (gDeg G i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hfix : σ i = i := by
      have := (Finset.mem_sdiff.mp hi).2
      rwa [Equiv.Perm.notMem_support] at this
    rw [hfix, lapCharMat_diag]
  rw [h1, one_mul, h2]

-- Classify multisets of integers >= 2 with sum <= 4
private lemma multiset_ge2_classify (s : Multiset ℕ) (hge : ∀ l ∈ s, 2 ≤ l) :
    (s.sum = 0 → s = 0) ∧
    (s.sum ≠ 1) ∧
    (s.sum = 2 → s = {2}) ∧
    (s.sum = 3 → s = {3}) ∧
    (s.sum = 4 → s = {4} ∨ s = {2, 2}) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨fun _ => rfl, by simp, by simp, by simp, by simp⟩
  | @cons a t ih =>
    have ha : 2 ≤ a := hge a (Multiset.mem_cons_self a t)
    have ht : ∀ l ∈ t, 2 ≤ l := fun l hl => hge l (Multiset.mem_cons_of_mem hl)
    rcases ih ht with ⟨ih0, ih1, ih2, ih3, _⟩
    simp only [Multiset.sum_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; omega
    · omega
    · intro h
      have ht0 : t = 0 := ih0 (by omega)
      subst ht0; simp at h; subst h; rfl
    · intro h
      have ht0 : t = 0 := ih0 (by omega)
      subst ht0; simp at h; subst h; rfl
    · intro h
      by_cases hts : t.sum = 0
      · left
        have ht0 : t = 0 := ih0 hts
        subst ht0; simp at h; subst h; rfl
      · right
        have ht2 : t.sum = 2 := by
          by_contra hne
          have hgt : t.sum ≥ 3 := by
            by_cases h1 : t.sum = 1
            · exact absurd h1 ih1
            · omega
          omega
        have ht_eq : t = {2} := ih2 ht2
        have ha2 : a = 2 := by omega
        subst ht_eq; subst ha2; rfl

private lemma perm_cycleType_of_card_le_4 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.support.card = 0 → σ = 1) ∧
    (σ.support.card ≠ 1) ∧
    (σ.support.card = 2 → σ.cycleType = {2}) ∧
    (σ.support.card = 3 → σ.cycleType = {3}) ∧
    (σ.support.card = 4 → σ.cycleType = {4} ∨ σ.cycleType = {2, 2}) := by
  have hsum : σ.cycleType.sum = σ.support.card := Equiv.Perm.sum_cycleType σ
  have hge : ∀ l ∈ σ.cycleType, 2 ≤ l := fun l hl => Equiv.Perm.two_le_of_mem_cycleType hl
  rcases multiset_ge2_classify σ.cycleType hge with ⟨c0, c1, c2, c3, c4⟩
  rw [hsum] at c0 c1 c2 c3 c4
  refine ⟨fun h => Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp h), c1, c2, c3, c4⟩

-- Support card = 2 characterization: σ = Equiv.swap u v
private lemma perm_card_two_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.support.card = 2 ↔ ∃ u v : Fin n, u ≠ v ∧ σ = Equiv.swap u v := by
  constructor
  · intro h
    rcases Finset.card_eq_two.mp h with ⟨u, v, huv, hsup⟩
    refine ⟨u, v, huv, ?_⟩
    have hu : σ u ≠ u := Equiv.Perm.mem_support.mp (by rw [hsup]; simp)
    have hv : σ v ≠ v := Equiv.Perm.mem_support.mp (by rw [hsup]; simp)
    have hsu : σ u ∈ σ.support := Equiv.Perm.apply_mem_support.mpr (by rw [hsup]; simp)
    have hsv : σ v ∈ σ.support := Equiv.Perm.apply_mem_support.mpr (by rw [hsup]; simp)
    rw [hsup] at hsu hsv
    have hσu : σ u = v := by simp at hsu; tauto
    have hσv : σ v = u := by simp at hsv; tauto
    refine Equiv.Perm.ext fun x => ?_
    by_cases hxu : x = u
    · subst hxu; simp [hσu]
    · by_cases hxv : x = v
      · subst hxv; simp [hσv, huv.symm]
      · have hnot : x ∉ σ.support := by rw [hsup]; simp [hxu, hxv]
        rw [Equiv.Perm.notMem_support.mp hnot, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  · rintro ⟨u, v, huv, rfl⟩
    rw [Equiv.Perm.support_swap huv, Finset.card_pair huv]

-- Fiberwise sum over swaps!
private lemma two_mul_sum_swaps {n : ℕ} (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n) → ℤ)
    (g : Fin n → Fin n → ℤ) (hfg : ∀ u v : Fin n, G.Adj u v → f (Equiv.swap u v) = g u v) :
    2 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ), f σ =
      ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then g u v else 0 := by
  set S : Finset (Fin n × Fin n) := univ.filter (fun p => G.Adj p.1 p.2)
  set T : Finset (Equiv.Perm (Fin n)) :=
    univ.filter (fun σ => σ.support.card = 2 ∧ PermInGraph G σ)
  have hrhs : (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then g u v else 0) =
      ∑ p ∈ S, g p.1 p.2 := by
    rw [← Finset.sum_product']
    simp [S, Finset.sum_filter]
  rw [hrhs]
  have hmaps : ∀ p ∈ S, Equiv.swap p.1 p.2 ∈ T := by
    intro p hp
    have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := G.ne_of_adj hadj
    simp only [T, Finset.mem_filter, mem_univ, true_and]
    refine ⟨by rw [Equiv.Perm.support_swap hne, Finset.card_pair hne], ?_⟩
    intro i hi
    rw [Equiv.Perm.support_swap hne, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa using hadj
    · simpa [Equiv.swap_apply_right] using hadj.symm
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hσ2 : σ.support.card = 2 := (Finset.mem_filter.mp hσ).2.1
  have hσg : PermInGraph G σ := (Finset.mem_filter.mp hσ).2.2
  rcases (perm_card_two_iff σ).mp hσ2 with ⟨u, v, huv, rfl⟩
  have hadj : G.Adj u v := by
    have hu : u ∈ (Equiv.swap u v).support := by rw [Equiv.Perm.support_swap huv]; simp
    simpa using hσg u hu
  have hfib : S.filter (fun p => Equiv.swap p.1 p.2 = Equiv.swap u v) = {(u, v), (v, u)} := by
    ext ⟨a, b⟩
    simp only [S, Finset.mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hab, heq⟩
      have hsup : ({a, b} : Finset (Fin n)) = {u, v} := by
        rw [← Equiv.Perm.support_swap (G.ne_of_adj hab), heq, Equiv.Perm.support_swap huv]
      have ha : a ∈ ({u, v} : Finset (Fin n)) := by rw [← hsup]; simp
      have hb : b ∈ ({u, v} : Finset (Fin n)) := by rw [← hsup]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      have hne : a ≠ b := G.ne_of_adj hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hadj, rfl⟩
      · exact ⟨hadj.symm, Equiv.swap_comm _ _⟩
  rw [hfib, Finset.sum_pair (by intro h; exact huv (Prod.mk.inj h).1)]
  rw [← hfg u v hadj, ← hfg v u hadj.symm, Equiv.swap_comm v u]
  ring

-- 3-cycle characterization and fiberwise sum
private def mkCycle3 {n : ℕ} (a b c : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap a b * Equiv.swap b c

private lemma mkCycle3_apply {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    mkCycle3 a b c a = b ∧ mkCycle3 a b c b = c ∧ mkCycle3 a b c c = a ∧
    (∀ x : Fin n, x ≠ a → x ≠ b → x ≠ c → mkCycle3 a b c x = x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mkCycle3, Equiv.swap_apply_of_ne_of_ne hab hca.symm]
  · simp [mkCycle3, Equiv.swap_apply_of_ne_of_ne hca hbc.symm]
  · simp [mkCycle3]
  · intro x hxa hxb hxc
    simp [mkCycle3, Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma mkCycle3_support {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (mkCycle3 a b c).support = {a, b, c} := by
  rcases mkCycle3_apply hab hbc hca with ⟨ha, hb, hc, hrest⟩
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx; by_contra h; push Not at h
    exact hx (hrest x h.1 h.2.1 h.2.2)
  · rintro (rfl | rfl | rfl)
    · rw [ha]; exact hab.symm
    · rw [hb]; exact hbc.symm
    · rw [hc]; exact hca.symm

private lemma perm_card_three_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.support.card = 3 ↔ ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ σ = mkCycle3 a b c := by
  constructor
  · intro h
    rcases Finset.card_eq_three.mp h with ⟨a, x, y, hax, hay, hxy, hsup⟩
    have ha_mem : a ∈ σ.support := by rw [hsup]; simp
    have hσa_mem : σ a ∈ σ.support := Equiv.Perm.apply_mem_support.mpr ha_mem
    have hσa_ne : σ a ≠ a := Equiv.Perm.mem_support.mp ha_mem
    have hσb_mem : σ (σ a) ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hσa_mem
    have hσb_ne : σ (σ a) ≠ σ a := Equiv.Perm.mem_support.mp hσa_mem
    have hσb_ne_a : σ (σ a) ≠ a := by
      intro heq
      -- Then {a, σ a} is closed under σ, leaving the 3rd element fixed!
      have hsub : ({a, σ a} : Finset (Fin n)) ⊆ σ.support := by
        intro z hz; simp at hz; rcases hz with rfl | rfl; exact ha_mem; exact hσa_mem
      have hne_sub : ({a, σ a} : Finset (Fin n)) ≠ σ.support := by
        intro heq2; have := congrArg Finset.card heq2
        rw [Finset.card_pair hσa_ne.symm, h] at this; omega
      obtain ⟨z, hz_sup, hz_not⟩ : ∃ z ∈ σ.support, z ∉ ({a, σ a} : Finset (Fin n)) := by
        by_contra hall; push Not at hall
        exact hne_sub (Finset.Subset.antisymm hsub hall)
      have hz_a : z ≠ a := fun hza => hz_not (by simp [hza])
      have hz_b : z ≠ σ a := fun hzb => hz_not (by simp [hzb])
      have hσz_mem : σ z ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hz_sup
      have hσz_ne_a : σ z ≠ a := fun h1 => hz_b (σ.injective (h1.trans heq.symm))
      have hσz_ne_b : σ z ≠ σ a := fun h1 => hz_a (σ.injective h1)
      -- σ.support has 3 elements: a, σ a, z! So σ z must be z!
      have hsup3 : σ.support = {a, σ a, z} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
        · rw [h, Finset.card_insert_of_notMem (by simp [hσa_ne.symm, hz_a.symm]),
            Finset.card_pair hz_b.symm]
      rw [hsup3] at hσz_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hσz_mem
      have hσz_eq : σ z = z := by tauto
      exact Equiv.Perm.mem_support.mp hz_sup hσz_eq
    set b := σ a
    set c := σ b
    have hab : a ≠ b := hσa_ne.symm
    have hbc : b ≠ c := hσb_ne.symm
    have hca : c ≠ a := hσb_ne_a
    have hsup3 : σ.support = {a, b, c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
      · rw [h, Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hbc]
    have hσc_mem : σ c ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hσb_mem
    have hσc_ne_c : σ c ≠ c := Equiv.Perm.mem_support.mp hσb_mem
    have hσc_ne_b : σ c ≠ b := fun h1 => hca (σ.injective h1)
    rw [hsup3] at hσc_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hσc_mem
    have hσc : σ c = a := by tauto
    refine ⟨a, b, c, hab, hbc, hca, ?_⟩
    rcases mkCycle3_apply hab hbc hca with ⟨ma, mb, mc, mrest⟩
    refine Equiv.Perm.ext fun w => ?_
    by_cases hwa : w = a
    · subst hwa; exact ma.symm
    · by_cases hwb : w = b
      · subst hwb; exact mb.symm
      · by_cases hwc : w = c
        · subst hwc; rw [hσc, mc]
        · have hnot : w ∉ σ.support := by rw [hsup3]; simp [hwa, hwb, hwc]
          rw [Equiv.Perm.notMem_support.mp hnot, mrest w hwa hwb hwc]
  · rintro ⟨a, b, c, hab, hbc, hca, rfl⟩
    rw [mkCycle3_support hab hbc hca, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
      Finset.card_pair hbc]

private lemma three_mul_sum_3cycles {n : ℕ} (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n) → ℤ)
    (g : Fin n → Fin n → Fin n → ℤ)
    (hfg : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → G.Adj c a → f (mkCycle3 a b c) = g a b c) :
    3 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3 ∧ PermInGraph G σ), f σ =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if G.Adj a b ∧ G.Adj b c ∧ G.Adj c a then g a b c else 0 := by
  set S : Finset ((Fin n × Fin n) × Fin n) :=
    univ.filter (fun p => G.Adj p.1.1 p.1.2 ∧ G.Adj p.1.2 p.2 ∧ G.Adj p.2 p.1.1)
  set T : Finset (Equiv.Perm (Fin n)) :=
    univ.filter (fun σ => σ.support.card = 3 ∧ PermInGraph G σ)
  have hrhs : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if G.Adj a b ∧ G.Adj b c ∧ G.Adj c a then g a b c else 0) =
      ∑ p ∈ S, g p.1.1 p.1.2 p.2 := by
    simp only [S, Finset.sum_filter]
    rw [← Finset.sum_product', ← Finset.sum_product']
    rfl
  rw [hrhs]
  have hmaps : ∀ p ∈ S, mkCycle3 p.1.1 p.1.2 p.2 ∈ T := by
    intro ⟨⟨a, b⟩, c⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hab, hbc, hca⟩
    have h1 : a ≠ b := G.ne_of_adj hab
    have h2 : b ≠ c := G.ne_of_adj hbc
    have h3 : c ≠ a := G.ne_of_adj hca
    simp only [T, Finset.mem_filter, mem_univ, true_and]
    refine ⟨(perm_card_three_iff _).mpr ⟨a, b, c, h1, h2, h3, rfl⟩, ?_⟩
    rcases mkCycle3_apply h1 h2 h3 with ⟨ma, mb, mc, _⟩
    intro i hi
    rw [mkCycle3_support h1 h2 h3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [ma]; exact hab
    · rw [mb]; exact hbc
    · rw [mc]; exact hca
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hσ3 : σ.support.card = 3 := (Finset.mem_filter.mp hσ).2.1
  have hσg : PermInGraph G σ := (Finset.mem_filter.mp hσ).2.2
  rcases (perm_card_three_iff σ).mp hσ3 with ⟨a, b, c, hab, hbc, hca, rfl⟩
  rcases mkCycle3_apply hab hbc hca with ⟨ma, mb, mc, _⟩
  have hadj1 : G.Adj a b := by
    rw [← ma]; exact hσg a (by rw [mkCycle3_support hab hbc hca]; simp)
  have hadj2 : G.Adj b c := by
    rw [← mb]; exact hσg b (by rw [mkCycle3_support hab hbc hca]; simp)
  have hadj3 : G.Adj c a := by
    rw [← mc]; exact hσg c (by rw [mkCycle3_support hab hbc hca]; simp)
  have hrot1 : mkCycle3 b c a = mkCycle3 a b c := by
    rcases mkCycle3_apply hbc hca hab with ⟨mb', mc', ma', mr'⟩
    rcases mkCycle3_apply hab hbc hca with ⟨ma0, mb0, mc0, mr0⟩
    refine Equiv.Perm.ext fun x => ?_
    by_cases hxa : x = a; · subst hxa; rw [ma', ma0]
    · by_cases hxb : x = b; · subst hxb; rw [mb', mb0]
      · by_cases hxc : x = c; · subst hxc; rw [mc', mc0]
        · rw [mr' x hxb hxc hxa, mr0 x hxa hxb hxc]
  have hrot2 : mkCycle3 c a b = mkCycle3 a b c := by
    rcases mkCycle3_apply hca hab hbc with ⟨mc', ma', mb', mr'⟩
    rcases mkCycle3_apply hab hbc hca with ⟨ma0, mb0, mc0, mr0⟩
    refine Equiv.Perm.ext fun x => ?_
    by_cases hxa : x = a; · subst hxa; rw [ma', ma0]
    · by_cases hxb : x = b; · subst hxb; rw [mb', mb0]
      · by_cases hxc : x = c; · subst hxc; rw [mc', mc0]
        · rw [mr' x hxc hxa hxb, mr0 x hxa hxb hxc]
  have hfib : S.filter (fun p => mkCycle3 p.1.1 p.1.2 p.2 = mkCycle3 a b c) =
      {((a, b), c), ((b, c), a), ((c, a), b)} := by
    ext ⟨⟨u, v⟩, w⟩
    simp only [S, Finset.mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨huv, hvw, hwu⟩, heq⟩
      have h1 : u ≠ v := G.ne_of_adj huv
      have h2 : v ≠ w := G.ne_of_adj hvw
      have h3 : w ≠ u := G.ne_of_adj hwu
      rcases mkCycle3_apply h1 h2 h3 with ⟨mu, mv, mw, _⟩
      have hsup : ({u, v, w} : Finset (Fin n)) = {a, b, c} := by
        rw [← mkCycle3_support h1 h2 h3, heq, mkCycle3_support hab hbc hca]
      have hu : u ∈ ({a, b, c} : Finset (Fin n)) := by rw [← hsup]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      have hv_eq : v = mkCycle3 a b c u := by rw [← heq, mu]
      have hw_eq : w = mkCycle3 a b c v := by rw [← heq, mv]
      rcases hu with rfl | rfl | rfl
      · rw [ma] at hv_eq; subst hv_eq; rw [mb] at hw_eq; subst hw_eq; left; exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rw [mb] at hv_eq; subst hv_eq; rw [mc] at hw_eq; subst hw_eq; right; left; exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rw [mc] at hv_eq; subst hv_eq; rw [ma] at hw_eq; subst hw_eq; right; right; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩)
      · exact ⟨⟨hadj1, hadj2, hadj3⟩, rfl⟩
      · exact ⟨⟨hadj2, hadj3, hadj1⟩, hrot1⟩
      · exact ⟨⟨hadj3, hadj1, hadj2⟩, hrot2⟩
  rw [hfib]
  have hne1 : ((a, b), c) ≠ ((b, c), a) := by intro h; exact hab (Prod.mk.inj (Prod.mk.inj h).1).1
  have hne2 : ((a, b), c) ≠ ((c, a), b) := by intro h; exact hca.symm (Prod.mk.inj (Prod.mk.inj h).1).1
  have hne3 : ((b, c), a) ≠ ((c, a), b) := by intro h; exact hbc (Prod.mk.inj (Prod.mk.inj h).1).1
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
  rw [← hfg a b c hadj1 hadj2 hadj3, ← hfg b c a hadj2 hadj3 hadj1, ← hfg c a b hadj3 hadj1 hadj2,
    hrot1, hrot2]
  ring

-- 4-element support dichotomy: either (2,2)-involution or 4-cycle!
private def mkCycle4 {n : ℕ} (a b c d : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap a b * Equiv.swap b c * Equiv.swap c d

private lemma mkCycle4_apply {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    mkCycle4 a b c d a = b ∧ mkCycle4 a b c d b = c ∧
    mkCycle4 a b c d c = d ∧ mkCycle4 a b c d d = a ∧
    (∀ x : Fin n, x ≠ a → x ≠ b → x ≠ c → x ≠ d → mkCycle4 a b c d x = x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [mkCycle4, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hab hac]
  · simp [mkCycle4, Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · simp [mkCycle4, Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  · simp [mkCycle4]
  · intro x hxa hxb hxc hxd
    simp [mkCycle4, Equiv.swap_apply_of_ne_of_ne hxc hxd, Equiv.swap_apply_of_ne_of_ne hxb hxc,
      Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma mkCycle4_support {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (mkCycle4 a b c d).support = {a, b, c, d} := by
  rcases mkCycle4_apply hab hac had hbc hbd hcd with ⟨ha, hb, hc, hd, hrest⟩
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx; by_contra h; push Not at h
    exact hx (hrest x h.1 h.2.1 h.2.2.1 h.2.2.2)
  · rintro (rfl | rfl | rfl | rfl)
    · rw [ha]; exact hab.symm
    · rw [hb]; exact hbc.symm
    · rw [hc]; exact hcd.symm
    · rw [hd]; exact had

private lemma mkCycle4_cycleType {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (mkCycle4 a b c d).cycleType = {4} := by
  set σ := mkCycle4 a b c d
  rcases mkCycle4_apply hab hac had hbc hbd hcd with ⟨ha, hb, hc, hd, _⟩
  have hsup : σ.support = {a, b, c, d} := mkCycle4_support hab hac had hbc hbd hcd
  have hcard : σ.support.card = 4 := by
    rw [hsup, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hcyc : σ.IsCycle := by
    refine ⟨a, by rw [ha]; exact hab.symm, ?_⟩
    have hpow : ∀ x ∈ σ.support, ∃ k : ℤ, (σ ^ k) a = x := by
      intro x hx
      rw [hsup] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simpa using ha⟩
      · refine ⟨2, ?_⟩
        rw [zpow_two, Equiv.Perm.mul_apply, ha, hb]
      · refine ⟨3, ?_⟩
        rw [show (3 : ℤ) = (2 : ℤ) + 1 from rfl, zpow_add, zpow_two, zpow_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, hb, hc]
    intro y hy
    exact hpow y (Equiv.Perm.mem_support.mpr hy)
  rw [hcyc.cycleType, hcard]

private lemma swap_mul_swap_apply {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Equiv.swap a b * Equiv.swap c d) a = b ∧ (Equiv.swap a b * Equiv.swap c d) b = a ∧
    (Equiv.swap a b * Equiv.swap c d) c = d ∧ (Equiv.swap a b * Equiv.swap c d) d = c ∧
    (∀ x : Fin n, x ≠ a → x ≠ b → x ≠ c → x ≠ d → (Equiv.swap a b * Equiv.swap c d) x = x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne hac had]
  · simp [Equiv.swap_apply_of_ne_of_ne hbc hbd]
  · simp [Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  · simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · intro x hxa hxb hxc hxd
    simp [Equiv.swap_apply_of_ne_of_ne hxc hxd, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma swap_mul_swap_support {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Equiv.swap a b * Equiv.swap c d).support = {a, b, c, d} := by
  rcases swap_mul_swap_apply hab hac had hbc hbd hcd with ⟨ha, hb, hc, hd, hrest⟩
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx; by_contra h; push Not at h
    exact hx (hrest x h.1 h.2.1 h.2.2.1 h.2.2.2)
  · rintro (rfl | rfl | rfl | rfl)
    · rw [ha]; exact hab.symm
    · rw [hb]; exact hab
    · rw [hc]; exact hcd.symm
    · rw [hd]; exact hcd

private lemma cycleType_swap_eq {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (Equiv.swap a b).cycleType = {2} := by
  have hcard : (Equiv.swap a b).support.card = 2 := by
    rw [Equiv.Perm.support_swap hab, Finset.card_pair hab]
  exact (perm_cycleType_of_card_le_4 (Equiv.swap a b)).2.2.1 hcard

private lemma swap_mul_swap_cycleType {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Equiv.swap a b * Equiv.swap c d).cycleType = {2, 2} := by
  have hdisj : Equiv.Perm.Disjoint (Equiv.swap a b) (Equiv.swap c d) := by
    intro x
    by_cases hx : x = a ∨ x = b
    · right
      rcases hx with rfl | rfl
      · exact Equiv.swap_apply_of_ne_of_ne hac had
      · exact Equiv.swap_apply_of_ne_of_ne hbc hbd
    · left
      push Not at hx
      exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
  rw [hdisj.cycleType_mul, cycleType_swap_eq hab, cycleType_swap_eq hcd]
  exact Multiset.singleton_add 2 {2}

private lemma perm_card_four_dichotomy {n : ℕ} (σ : Equiv.Perm (Fin n)) (h4 : σ.support.card = 4) :
    (∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      σ = Equiv.swap a b * Equiv.swap c d) ∨
    (∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      σ = mkCycle4 a b c d) := by
  have hne_empty : σ.support.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne_empty with ⟨a, ha_mem⟩
  set b := σ a
  have hb_mem : b ∈ σ.support := Equiv.Perm.apply_mem_support.mpr ha_mem
  have hab : a ≠ b := (Equiv.Perm.mem_support.mp ha_mem).symm
  by_cases hba : σ b = a
  · -- Remaining 2 elements form a second transposition
    have hrem_card : (σ.support \ {a, b}).card = 2 := by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ σ.support := by
        intro x hx; simp at hx; rcases hx with rfl | rfl; exact ha_mem; exact hb_mem
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h4, Finset.card_pair hab]
    rcases Finset.card_eq_two.mp hrem_card with ⟨c, d, hcd, hrem⟩
    have hc_mem : c ∈ σ.support := by
      have : c ∈ σ.support \ {a, b} := by rw [hrem]; simp
      exact (Finset.mem_sdiff.mp this).1
    have hd_mem : d ∈ σ.support := by
      have : d ∈ σ.support \ {a, b} := by rw [hrem]; simp
      exact (Finset.mem_sdiff.mp this).1
    have hac : a ≠ c := by
      have : c ∉ ({a, b} : Finset (Fin n)) := (Finset.mem_sdiff.mp (by rw [hrem]; simp)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact Ne.symm this.1
    have hbc : b ≠ c := by
      have : c ∉ ({a, b} : Finset (Fin n)) := (Finset.mem_sdiff.mp (by rw [hrem]; simp)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact Ne.symm this.2
    have had : a ≠ d := by
      have : d ∉ ({a, b} : Finset (Fin n)) := (Finset.mem_sdiff.mp (by rw [hrem]; simp)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact Ne.symm this.1
    have hbd : b ≠ d := by
      have : d ∉ ({a, b} : Finset (Fin n)) := (Finset.mem_sdiff.mp (by rw [hrem]; simp)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact Ne.symm this.2
    have hsup4 : σ.support = {a, b, c, d} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
      · rw [h4, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    have hσc_mem : σ c ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hc_mem
    have hσc_ne_c : σ c ≠ c := Equiv.Perm.mem_support.mp hc_mem
    have hσc_ne_a : σ c ≠ a := fun h => hbc (σ.injective (hba.trans h.symm))
    have hσc_ne_b : σ c ≠ b := fun h => hac (σ.injective h.symm)
    rw [hsup4] at hσc_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hσc_mem
    have hσc : σ c = d := by tauto
    have hσd_mem : σ d ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hd_mem
    have hσd_ne_d : σ d ≠ d := Equiv.Perm.mem_support.mp hd_mem
    have hσd_ne_a : σ d ≠ a := fun h => hbd (σ.injective (hba.trans h.symm))
    have hσd_ne_b : σ d ≠ b := fun h => had (σ.injective h.symm)
    rw [hsup4] at hσd_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hσd_mem
    have hσd : σ d = c := by tauto
    left
    refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
    rcases swap_mul_swap_apply hab hac had hbc hbd hcd with ⟨ma, mb, mc, md, mrest⟩
    refine Equiv.Perm.ext fun x => ?_
    by_cases hxa : x = a; · subst hxa; exact ma.symm
    · by_cases hxb : x = b; · subst hxb; rw [hba, mb]
      · by_cases hxc : x = c; · subst hxc; rw [hσc, mc]
        · by_cases hxd : x = d; · subst hxd; rw [hσd, md]
          · have hnot : x ∉ σ.support := by rw [hsup4]; simp [hxa, hxb, hxc, hxd]
            rw [Equiv.Perm.notMem_support.mp hnot, mrest x hxa hxb hxc hxd]
  · -- σ b ≠ a: must be a 4-cycle!
    set c := σ b
    have hc_mem : c ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hb_mem
    have hac : a ≠ c := Ne.symm hba
    have hbc : b ≠ c := (Equiv.Perm.mem_support.mp hb_mem).symm
    have hσc_ne_a : σ c ≠ a := by
      intro hca
      -- {a, b, c} closed under σ, leaving 4th element fixed!
      have hsub : ({a, b, c} : Finset (Fin n)) ⊆ σ.support := by
        intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
      have hcard_rem : (σ.support \ {a, b, c}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h4,
          Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      rcases Finset.card_eq_one.mp hcard_rem with ⟨d, hrem⟩
      have hd_mem : d ∈ σ.support := (Finset.mem_sdiff.mp (by rw [hrem]; simp)).1
      have hd_not : d ∉ ({a, b, c} : Finset (Fin n)) := (Finset.mem_sdiff.mp (by rw [hrem]; simp)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
      have hsup4 : σ.support = {a, b, c, d} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
        · rw [h4, Finset.card_insert_of_notMem (by simp [hab, hac, Ne.symm hd_not.1]),
            Finset.card_insert_of_notMem (by simp [hbc, Ne.symm hd_not.2.1]),
            Finset.card_pair (Ne.symm hd_not.2.2)]
      have hσd_mem : σ d ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hd_mem
      have hσd_ne_a : σ d ≠ a := fun h => hd_not.2.2 (σ.injective (h.trans hca.symm))
      have hσd_ne_b : σ d ≠ b := fun h => hd_not.1 (σ.injective h)
      have hσd_ne_c : σ d ≠ c := fun h => hd_not.2.1 (σ.injective h)
      rw [hsup4] at hσd_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hσd_mem
      have hσd : σ d = d := by tauto
      exact Equiv.Perm.mem_support.mp hd_mem hσd
    set d := σ c
    have hd_mem : d ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hc_mem
    have had : a ≠ d := Ne.symm hσc_ne_a
    have hcd : c ≠ d := (Equiv.Perm.mem_support.mp hc_mem).symm
    have hbd : b ≠ d := fun h => hac (σ.injective h)
    have hsup4 : σ.support = {a, b, c, d} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
      · rw [h4, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    have hσd_mem : σ d ∈ σ.support := Equiv.Perm.apply_mem_support.mpr hd_mem
    have hσd_ne_b : σ d ≠ b := fun h => had (σ.injective h.symm)
    have hσd_ne_c : σ d ≠ c := fun h => hbd (σ.injective h.symm)
    have hσd_ne_d : σ d ≠ d := Equiv.Perm.mem_support.mp hd_mem
    rw [hsup4] at hσd_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hσd_mem
    have hσd : σ d = a := by tauto
    right
    refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
    rcases mkCycle4_apply hab hac had hbc hbd hcd with ⟨ma, mb, mc, md, mrest⟩
    refine Equiv.Perm.ext fun x => ?_
    by_cases hxa : x = a; · subst hxa; exact ma.symm
    · by_cases hxb : x = b; · subst hxb; exact mb.symm
      · by_cases hxc : x = c; · subst hxc; exact mc.symm
        · by_cases hxd : x = d; · subst hxd; rw [hσd, md]
          · have hnot : x ∉ σ.support := by rw [hsup4]; simp [hxa, hxb, hxc, hxd]
            rw [Equiv.Perm.notMem_support.mp hnot, mrest x hxa hxb hxc hxd]

private lemma perm_cycleType_22_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.cycleType = {2, 2} ↔
      ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        σ = Equiv.swap a b * Equiv.swap c d := by
  constructor
  · intro h
    have h4 : σ.support.card = 4 := by
      rw [← Equiv.Perm.sum_cycleType, h]; decide
    rcases perm_card_four_dichotomy σ h4 with h22 | ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
    · exact h22
    · rw [mkCycle4_cycleType hab hac had hbc hbd hcd] at h
      exfalso; exact absurd h (by decide)
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
    exact swap_mul_swap_cycleType hab hac had hbc hbd hcd

private lemma perm_cycleType_4_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.cycleType = {4} ↔
      ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        σ = mkCycle4 a b c d := by
  constructor
  · intro h
    have h4 : σ.support.card = 4 := by
      rw [← Equiv.Perm.sum_cycleType, h]; decide
    rcases perm_card_four_dichotomy σ h4 with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ | h4c
    · rw [swap_mul_swap_cycleType hab hac had hbc hbd hcd] at h
      exfalso; exact absurd h (by decide)
    · exact h4c
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
    exact mkCycle4_cycleType hab hac had hbc hbd hcd

private lemma eight_mul_card_22 {n : ℕ} (G : SimpleGraph (Fin n)) :
    8 * ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
        σ.cycleType = {2, 2} ∧ PermInGraph G σ)).card : ℤ) =
      (∑ v : Fin n, gDeg G v) ^ 2 - 4 * (∑ v : Fin n, gDeg G v ^ 2) + 2 * (∑ v : Fin n, gDeg G v) := by
  set S : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    univ.filter (fun p => G.Adj p.1.1 p.1.2 ∧ G.Adj p.2.1 p.2.2 ∧
      p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)
  set T : Finset (Equiv.Perm (Fin n)) :=
    univ.filter (fun σ => σ.cycleType = {2, 2} ∧ PermInGraph G σ)
  have hmaps : ∀ p ∈ S, Equiv.swap p.1.1 p.1.2 * Equiv.swap p.2.1 p.2.2 ∈ T := by
    intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hab_adj, hcd_adj, hac, had, hbc, hbd⟩
    have hab : a ≠ b := G.ne_of_adj hab_adj
    have hcd : c ≠ d := G.ne_of_adj hcd_adj
    simp only [T, Finset.mem_filter, mem_univ, true_and]
    refine ⟨swap_mul_swap_cycleType hab hac had hbc hbd hcd, ?_⟩
    rcases swap_mul_swap_apply hab hac had hbc hbd hcd with ⟨ma, mb, mc, md, _⟩
    intro i hi
    rw [swap_mul_swap_support hab hac had hbc hbd hcd] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rw [ma]; exact hab_adj
    · rw [mb]; exact hab_adj.symm
    · rw [mc]; exact hcd_adj
    · rw [md]; exact hcd_adj.symm
  have hcard_eq : (S.card : ℤ) = 8 * (T.card : ℤ) := by
    have hnat : S.card = ∑ σ ∈ T, (S.filter (fun p => Equiv.swap p.1.1 p.1.2 * Equiv.swap p.2.1 p.2.2 = σ)).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise hmaps)
    have hfib_card : ∀ σ ∈ T, (S.filter (fun p => Equiv.swap p.1.1 p.1.2 * Equiv.swap p.2.1 p.2.2 = σ)).card = 8 := by
      intro σ hσ
      have hct : σ.cycleType = {2, 2} := (Finset.mem_filter.mp hσ).2.1
      have hpg : PermInGraph G σ := (Finset.mem_filter.mp hσ).2.2
      rcases (perm_cycleType_22_iff σ).mp hct with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
      rcases swap_mul_swap_apply hab hac had hbc hbd hcd with ⟨ma, mb, mc, md, _⟩
      have hsup : (Equiv.swap a b * Equiv.swap c d).support = {a, b, c, d} :=
        swap_mul_swap_support hab hac had hbc hbd hcd
      have hadj1 : G.Adj a b := by rw [← ma]; exact hpg a (by rw [hsup]; simp)
      have hadj2 : G.Adj c d := by rw [← mc]; exact hpg c (by rw [hsup]; simp)
      have hcomm : Equiv.swap c d * Equiv.swap a b = Equiv.swap a b * Equiv.swap c d := by
        apply Equiv.Perm.Disjoint.commute
        intro x
        by_cases hx : x = c ∨ x = d
        · right; rcases hx with rfl | rfl
          · exact Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
          · exact Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm
        · left; push Not at hx; exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
      set F8 : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
        {((a, b), (c, d)), ((a, b), (d, c)), ((b, a), (c, d)), ((b, a), (d, c)),
         ((c, d), (a, b)), ((c, d), (b, a)), ((d, c), (a, b)), ((d, c), (b, a))}
      have hfib : S.filter (fun p => Equiv.swap p.1.1 p.1.2 * Equiv.swap p.2.1 p.2.2 =
          Equiv.swap a b * Equiv.swap c d) = F8 := by
        ext ⟨⟨u, v⟩, ⟨x, y⟩⟩
        simp only [S, F8, Finset.mem_filter, mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨huv_a, hxy_a, hux, huy, hvx, hvy⟩, heq⟩
          have huv : u ≠ v := G.ne_of_adj huv_a
          have hxy : x ≠ y := G.ne_of_adj hxy_a
          rcases swap_mul_swap_apply huv hux huy hvx hvy hxy with ⟨mu, mv, mx, my, _⟩
          have hsup2 : ({u, v, x, y} : Finset (Fin n)) = {a, b, c, d} := by
            rw [← swap_mul_swap_support huv hux huy hvx hvy hxy, heq, hsup]
          have hu : u ∈ ({a, b, c, d} : Finset (Fin n)) := by rw [← hsup2]; simp
          have hx : x ∈ ({a, b, c, d} : Finset (Fin n)) := by rw [← hsup2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hx
          have hv_eq : v = (Equiv.swap a b * Equiv.swap c d) u := by rw [← heq, mu]
          have hy_eq : y = (Equiv.swap a b * Equiv.swap c d) x := by rw [← heq, mx]
          rcases hu with rfl | rfl | rfl | rfl
          · rw [ma] at hv_eq; subst hv_eq
            rcases hx with rfl | rfl | rfl | rfl
            · exact absurd rfl hux
            · exact absurd rfl hvx
            · rw [mc] at hy_eq; subst hy_eq; simp
            · rw [md] at hy_eq; subst hy_eq; simp
          · rw [mb] at hv_eq; subst hv_eq
            rcases hx with rfl | rfl | rfl | rfl
            · exact absurd rfl hvx
            · exact absurd rfl hux
            · rw [mc] at hy_eq; subst hy_eq; simp
            · rw [md] at hy_eq; subst hy_eq; simp
          · rw [mc] at hv_eq; subst hv_eq
            rcases hx with rfl | rfl | rfl | rfl
            · rw [ma] at hy_eq; subst hy_eq; simp
            · rw [mb] at hy_eq; subst hy_eq; simp
            · exact absurd rfl hux
            · exact absurd rfl hvx
          · rw [md] at hv_eq; subst hv_eq
            rcases hx with rfl | rfl | rfl | rfl
            · rw [ma] at hy_eq; subst hy_eq; simp
            · rw [mb] at hy_eq; subst hy_eq; simp
            · exact absurd rfl hvx
            · exact absurd rfl hux
        · intro hmem
          rcases hmem with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
            ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
            ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
            ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hadj1, hadj2, hac, had, hbc, hbd⟩, rfl⟩
          · exact ⟨⟨hadj1, hadj2.symm, had, hac, hbd, hbc⟩, by rw [Equiv.swap_comm x y]⟩
          · exact ⟨⟨hadj1.symm, hadj2, hbc, hbd, hac, had⟩, by rw [Equiv.swap_comm u v]⟩
          · exact ⟨⟨hadj1.symm, hadj2.symm, hbd, hbc, had, hac⟩, by rw [Equiv.swap_comm u v, Equiv.swap_comm x y]⟩
          · exact ⟨⟨hadj2, hadj1, hac.symm, hbc.symm, had.symm, hbd.symm⟩, hcomm⟩
          · exact ⟨⟨hadj2, hadj1.symm, hbc.symm, hac.symm, hbd.symm, had.symm⟩, by rw [Equiv.swap_comm x y, hcomm]⟩
          · exact ⟨⟨hadj2.symm, hadj1, had.symm, hbd.symm, hac.symm, hbc.symm⟩, by rw [Equiv.swap_comm u v, hcomm]⟩
          · exact ⟨⟨hadj2.symm, hadj1.symm, hbd.symm, had.symm, hbc.symm, hac.symm⟩, by rw [Equiv.swap_comm u v, Equiv.swap_comm x y, hcomm]⟩
      rw [hfib]
      simp only [F8]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]),
        Finset.card_pair (by intro h; exact hab (Prod.mk.inj (Prod.mk.inj h).2).1)]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm] at hnat
    exact_mod_cast hnat
  rw [← hcard_eq]
  -- Evaluate (S.card : ℤ) by inclusion-exclusion on each edge (a, b)!
  have hS_sum : (S.card : ℤ) =
      ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then
        ∑ c : Fin n, ∑ d : Fin n,
          if G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then (1 : ℤ) else 0
      else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one, S, Finset.sum_filter]
    calc (∑ x : (Fin n × Fin n) × (Fin n × Fin n),
            if G.Adj x.1.1 x.1.2 ∧ G.Adj x.2.1 x.2.2 ∧
              x.1.1 ≠ x.2.1 ∧ x.1.1 ≠ x.2.2 ∧ x.1.2 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2 then (1 : ℤ) else 0)
        = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
            if G.Adj p.1 p.2 ∧ G.Adj q.1 q.2 ∧
              p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 then (1 : ℤ) else 0 := by
              rw [Fintype.sum_prod_type]
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            if G.Adj a b ∧ G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then (1 : ℤ) else 0 := by
              simp only [Fintype.sum_prod_type]
      _ = _ := by
              congr 1; ext a; congr 1; ext b
              by_cases hab : G.Adj a b <;> simp [hab]
  rw [hS_sum]
  have hinner : ∀ a b : Fin n, G.Adj a b →
      (∑ c : Fin n, ∑ d : Fin n, if G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then (1 : ℤ) else 0) =
      (∑ v : Fin n, gDeg G v) - 2 * gDeg G a - 2 * gDeg G b + 2 := by
    intro a b hab
    have hne : a ≠ b := G.ne_of_adj hab
    have hpt : ∀ c d : Fin n,
        (if G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then (1 : ℤ) else 0) =
        (if G.Adj c d then (1 : ℤ) else 0) -
        (if G.Adj c d ∧ c = a then 1 else 0) -
        (if G.Adj c d ∧ d = a then 1 else 0) -
        (if G.Adj c d ∧ c = b then 1 else 0) -
        (if G.Adj c d ∧ d = b then 1 else 0) +
        (if G.Adj c d ∧ c = a ∧ d = b then 1 else 0) +
        (if G.Adj c d ∧ c = b ∧ d = a then 1 else 0) := by
      intro c d
      by_cases hcd : G.Adj c d
      · have hcd_ne : c ≠ d := G.ne_of_adj hcd
        by_cases hca : c = a
        · subst hca
          by_cases hdb : d = b
          · subst hdb; simp [hcd, hne, hne.symm]
          · simp [hcd, hne, hne.symm, hcd_ne, hcd_ne.symm, hdb]
        · by_cases hcb : c = b
          · subst hcb
            by_cases hda : d = a
            · subst hda; simp [hcd, hne, hne.symm]
            · simp [hcd, hne, hne.symm, hcd_ne, hcd_ne.symm, hda]
          · by_cases hda : d = a
            · subst hda; simp [hcd, hne, hne.symm, hca, hcb]
            · by_cases hdb : d = b
              · subst hdb; simp [hcd, hne, hne.symm, hca, hcb]
              · simp [hcd, hca, hcb, hda, hdb, Ne.symm hca, Ne.symm hcb, Ne.symm hda, Ne.symm hdb]
      · simp [hcd]
    have hdeg : ∀ u : Fin n, (∑ v : Fin n, if G.Adj u v then (1 : ℤ) else 0) = gDeg G u := by
      intro u; unfold gDeg
      rw [Finset.sum_boole, SimpleGraph.degree]
      congr 2; ext v; simp [SimpleGraph.mem_neighborFinset]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have htot : (∑ c : Fin n, ∑ d : Fin n, if G.Adj c d then (1 : ℤ) else 0) = ∑ v : Fin n, gDeg G v := by
      simp only [hdeg]
    have h1 : (∑ c : Fin n, ∑ d : Fin n, if G.Adj c d ∧ c = a then (1 : ℤ) else 0) = gDeg G a := by
      rw [← hdeg a, Finset.sum_comm]
      congr 1; ext d
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca]
      · intro h; exact absurd (mem_univ a) h
    have h2 : (∑ c : Fin n, ∑ d : Fin n, if G.Adj c d ∧ d = a then (1 : ℤ) else 0) = gDeg G a := by
      calc (∑ c : Fin n, ∑ d : Fin n, if G.Adj c d ∧ d = a then (1 : ℤ) else 0)
          = ∑ c : Fin n, if G.Adj a c then (1 : ℤ) else 0 := by
              congr 1; ext c
              rw [Finset.sum_eq_single a]
              · simp [G.adj_comm]
              · intro d _ hda; simp [hda]
              · intro h; exact absurd (mem_univ a) h
        _ = gDeg G a := hdeg a
    have h3 : (∑ c : Fin n, ∑ d : Fin n, if G.Adj c d ∧ c = b then (1 : ℤ) else 0) = gDeg G b := by
      rw [Finset.sum_comm]
      calc (∑ d : Fin n, ∑ c : Fin n, if G.Adj c d ∧ c = b then (1 : ℤ) else 0)
          = ∑ d : Fin n, if G.Adj b d then (1 : ℤ) else 0 := by
              congr 1; ext d
              rw [Finset.sum_eq_single b]
              · simp
              · intro c _ hcb; simp [hcb]
              · intro h; exact absurd (mem_univ b) h
        _ = gDeg G b := hdeg b
    have h4 : (∑ c : Fin n, ∑ d : Fin n, if G.Adj c d ∧ d = b then (1 : ℤ) else 0) = gDeg G b := by
      calc (∑ c : Fin n, ∑ d : Fin n, if G.Adj c d ∧ d = b then (1 : ℤ) else 0)
          = ∑ c : Fin n, if G.Adj b c then (1 : ℤ) else 0 := by
              congr 1; ext c
              rw [Finset.sum_eq_single b]
              · simp [G.adj_comm]
              · intro d _ hdb; simp [hdb]
              · intro h; exact absurd (mem_univ b) h
        _ = gDeg G b := hdeg b
    have h5 : (∑ c : Fin n, ∑ d : Fin n, if G.Adj c d ∧ c = a ∧ d = b then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hab]
        · intro d _ hdb; simp [hdb]
        · intro h; exact absurd (mem_univ b) h
      · intro c _ hca; apply Finset.sum_eq_zero; intro d _; simp [hca]
      · intro h; exact absurd (mem_univ a) h
    have h6 : (∑ c : Fin n, ∑ d : Fin n, if G.Adj c d ∧ c = b ∧ d = a then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [hab.symm]
        · intro d _ hda; simp [hda]
        · intro h; exact absurd (mem_univ a) h
      · intro c _ hcb; apply Finset.sum_eq_zero; intro d _; simp [hcb]
      · intro h; exact absurd (mem_univ b) h
    rw [htot, h1, h2, h3, h4, h5, h6]
    ring
  have hsum_eq : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then
      ∑ c : Fin n, ∑ d : Fin n, if G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then (1 : ℤ) else 0
    else 0) = ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then
      (∑ v : Fin n, gDeg G v) - 2 * gDeg G a - 2 * gDeg G b + 2 else 0 := by
    congr 1; ext a; congr 1; ext b
    split_ifs with hab
    · exact hinner a b hab
    · rfl
  rw [hsum_eq]
  have hdeg : ∀ u : Fin n, (∑ v : Fin n, if G.Adj u v then (1 : ℤ) else 0) = gDeg G u := by
    intro u; unfold gDeg
    rw [Finset.sum_boole, SimpleGraph.degree]
    congr 2; ext v; simp [SimpleGraph.mem_neighborFinset]
  have hsp : ∀ a b : Fin n,
      (if G.Adj a b then (∑ v : Fin n, gDeg G v) - 2 * gDeg G a - 2 * gDeg G b + 2 else 0) =
      (∑ v : Fin n, gDeg G v) * (if G.Adj a b then (1 : ℤ) else 0) -
      2 * (gDeg G a * (if G.Adj a b then (1 : ℤ) else 0)) -
      2 * (gDeg G b * (if G.Adj a b then (1 : ℤ) else 0)) +
      2 * (if G.Adj a b then (1 : ℤ) else 0) := by
    intro a b; split_ifs <;> ring
  simp only [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have ha1 : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then (1 : ℤ) else 0) = ∑ v : Fin n, gDeg G v := by
    simp only [hdeg]
  have ha3 : (∑ a : Fin n, ∑ b : Fin n, gDeg G b * if G.Adj a b then (1 : ℤ) else 0) = ∑ v : Fin n, gDeg G v ^ 2 := by
    rw [Finset.sum_comm]
    have : ∀ b : Fin n, (∑ a : Fin n, gDeg G b * if G.Adj a b then (1 : ℤ) else 0) = gDeg G b ^ 2 := by
      intro b; rw [← Finset.mul_sum]
      have hcomm : (∑ a : Fin n, if G.Adj a b then (1 : ℤ) else 0) = gDeg G b := by
        rw [← hdeg b]; congr 1; ext a; simp [G.adj_comm]
      rw [hcomm, pow_two]
    simp only [this]
  simp only [hdeg, ← pow_two]
  rw [ha3]; ring

private lemma four_mul_card_4cycles {n : ℕ} (G : SimpleGraph (Fin n)) :
    4 * ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
        σ.cycleType = {4} ∧ PermInGraph G σ)).card : ℤ) =
      ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then
        (∑ w : Fin n, if G.Adj u w ∧ G.Adj v w then (1 : ℤ) else 0) *
        ((∑ w : Fin n, if G.Adj u w ∧ G.Adj v w then (1 : ℤ) else 0) - 1)
      else 0 := by
  set S : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    univ.filter (fun p => G.Adj p.1.1 p.1.2 ∧ G.Adj p.1.2 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧
      G.Adj p.2.2 p.1.1 ∧ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)
  set T : Finset (Equiv.Perm (Fin n)) :=
    univ.filter (fun σ => σ.cycleType = {4} ∧ PermInGraph G σ)
  have hmaps : ∀ p ∈ S, mkCycle4 p.1.1 p.1.2 p.2.1 p.2.2 ∈ T := by
    intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hab_a, hbc_a, hcd_a, hda_a, hac, hbd⟩
    have hab : a ≠ b := G.ne_of_adj hab_a
    have hbc : b ≠ c := G.ne_of_adj hbc_a
    have hcd : c ≠ d := G.ne_of_adj hcd_a
    have had : a ≠ d := (G.ne_of_adj hda_a).symm
    simp only [T, Finset.mem_filter, mem_univ, true_and]
    refine ⟨mkCycle4_cycleType hab hac had hbc hbd hcd, ?_⟩
    rcases mkCycle4_apply hab hac had hbc hbd hcd with ⟨ma, mb, mc, md, _⟩
    intro i hi
    rw [mkCycle4_support hab hac had hbc hbd hcd] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rw [ma]; exact hab_a
    · rw [mb]; exact hbc_a
    · rw [mc]; exact hcd_a
    · rw [md]; exact hda_a
  have hcard_eq : (S.card : ℤ) = 4 * (T.card : ℤ) := by
    have hnat : S.card = ∑ σ ∈ T, (S.filter (fun p => mkCycle4 p.1.1 p.1.2 p.2.1 p.2.2 = σ)).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise hmaps)
    have hfib_card : ∀ σ ∈ T, (S.filter (fun p => mkCycle4 p.1.1 p.1.2 p.2.1 p.2.2 = σ)).card = 4 := by
      intro σ hσ
      have hct : σ.cycleType = {4} := (Finset.mem_filter.mp hσ).2.1
      have hpg : PermInGraph G σ := (Finset.mem_filter.mp hσ).2.2
      rcases (perm_cycleType_4_iff σ).mp hct with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
      rcases mkCycle4_apply hab hac had hbc hbd hcd with ⟨ma, mb, mc, md, mr⟩
      have hsup : (mkCycle4 a b c d).support = {a, b, c, d} :=
        mkCycle4_support hab hac had hbc hbd hcd
      have hadj1 : G.Adj a b := by rw [← ma]; exact hpg a (by rw [hsup]; simp)
      have hadj2 : G.Adj b c := by rw [← mb]; exact hpg b (by rw [hsup]; simp)
      have hadj3 : G.Adj c d := by rw [← mc]; exact hpg c (by rw [hsup]; simp)
      have hadj4 : G.Adj d a := by rw [← md]; exact hpg d (by rw [hsup]; simp)
      have hrot1 : mkCycle4 b c d a = mkCycle4 a b c d := by
        rcases mkCycle4_apply hbc hbd hab.symm hcd hac.symm had.symm with ⟨mb', mc', md', ma', mr'⟩
        refine Equiv.Perm.ext fun x => ?_
        by_cases hxa : x = a; · subst hxa; rw [ma', ma]
        · by_cases hxb : x = b; · subst hxb; rw [mb', mb]
          · by_cases hxc : x = c; · subst hxc; rw [mc', mc]
            · by_cases hxd : x = d; · subst hxd; rw [md', md]
              · rw [mr' x hxb hxc hxd hxa, mr x hxa hxb hxc hxd]
      have hrot2 : mkCycle4 c d a b = mkCycle4 a b c d := by
        rcases mkCycle4_apply hcd hac.symm hbc.symm had.symm hbd.symm hab with ⟨mc', md', ma', mb', mr'⟩
        refine Equiv.Perm.ext fun x => ?_
        by_cases hxa : x = a; · subst hxa; rw [ma', ma]
        · by_cases hxb : x = b; · subst hxb; rw [mb', mb]
          · by_cases hxc : x = c; · subst hxc; rw [mc', mc]
            · by_cases hxd : x = d; · subst hxd; rw [md', md]
              · rw [mr' x hxc hxd hxa hxb, mr x hxa hxb hxc hxd]
      have hrot3 : mkCycle4 d a b c = mkCycle4 a b c d := by
        rcases mkCycle4_apply had.symm hbd.symm hcd.symm hab hac hbc with ⟨md', ma', mb', mc', mr'⟩
        refine Equiv.Perm.ext fun x => ?_
        by_cases hxa : x = a; · subst hxa; rw [ma', ma]
        · by_cases hxb : x = b; · subst hxb; rw [mb', mb]
          · by_cases hxc : x = c; · subst hxc; rw [mc', mc]
            · by_cases hxd : x = d; · subst hxd; rw [md', md]
              · rw [mr' x hxd hxa hxb hxc, mr x hxa hxb hxc hxd]
      set F4 : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
        {((a, b), (c, d)), ((b, c), (d, a)), ((c, d), (a, b)), ((d, a), (b, c))}
      have hfib : S.filter (fun p => mkCycle4 p.1.1 p.1.2 p.2.1 p.2.2 = mkCycle4 a b c d) = F4 := by
        ext ⟨⟨u, v⟩, ⟨x, y⟩⟩
        simp only [S, F4, Finset.mem_filter, mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨huv_a, hvx_a, hxy_a, hyu_a, hux, hvy⟩, heq⟩
          have huv : u ≠ v := G.ne_of_adj huv_a
          have hvx : v ≠ x := G.ne_of_adj hvx_a
          have hxy : x ≠ y := G.ne_of_adj hxy_a
          have huy : u ≠ y := (G.ne_of_adj hyu_a).symm
          rcases mkCycle4_apply huv hux huy hvx hvy hxy with ⟨mu, mv, mx, my, _⟩
          have hsup2 : ({u, v, x, y} : Finset (Fin n)) = {a, b, c, d} := by
            rw [← mkCycle4_support huv hux huy hvx hvy hxy, heq, hsup]
          have hu : u ∈ ({a, b, c, d} : Finset (Fin n)) := by rw [← hsup2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          have hv_eq : v = mkCycle4 a b c d u := by rw [← heq, mu]
          have hx_eq : x = mkCycle4 a b c d v := by rw [← heq, mv]
          have hy_eq : y = mkCycle4 a b c d x := by rw [← heq, mx]
          rcases hu with rfl | rfl | rfl | rfl
          · rw [ma] at hv_eq; subst hv_eq; rw [mb] at hx_eq; subst hx_eq; rw [mc] at hy_eq; subst hy_eq; simp
          · rw [mb] at hv_eq; subst hv_eq; rw [mc] at hx_eq; subst hx_eq; rw [md] at hy_eq; subst hy_eq; simp
          · rw [mc] at hv_eq; subst hv_eq; rw [md] at hx_eq; subst hx_eq; rw [ma] at hy_eq; subst hy_eq; simp
          · rw [md] at hv_eq; subst hv_eq; rw [ma] at hx_eq; subst hx_eq; rw [mb] at hy_eq; subst hy_eq; simp
        · rintro (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
            ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
          · exact ⟨⟨hadj1, hadj2, hadj3, hadj4, hac, hbd⟩, rfl⟩
          · exact ⟨⟨hadj2, hadj3, hadj4, hadj1, hbd, hac.symm⟩, hrot1⟩
          · exact ⟨⟨hadj3, hadj4, hadj1, hadj2, hac.symm, hbd.symm⟩, hrot2⟩
          · exact ⟨⟨hadj4, hadj1, hadj2, hadj3, hbd.symm, hac⟩, hrot3⟩
      rw [hfib]
      simp only [F4]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]),
        Finset.card_pair (by intro h; exact hcd (Prod.mk.inj (Prod.mk.inj h).1).1)]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm] at hnat
    exact_mod_cast hnat
  rw [← hcard_eq]
  -- Evaluate (S.card : ℤ) as ∑_{u ≠ v} cn(u,v)*(cn(u,v)-1)!
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, S, Finset.sum_filter]
  calc (∑ x : (Fin n × Fin n) × (Fin n × Fin n),
          if G.Adj x.1.1 x.1.2 ∧ G.Adj x.1.2 x.2.1 ∧ G.Adj x.2.1 x.2.2 ∧
            G.Adj x.2.2 x.1.1 ∧ x.1.1 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2 then (1 : ℤ) else 0)
      = ∑ u : Fin n, ∑ w1 : Fin n, ∑ v : Fin n, ∑ w2 : Fin n,
          if G.Adj u w1 ∧ G.Adj w1 v ∧ G.Adj v w2 ∧ G.Adj w2 u ∧ u ≠ v ∧ w1 ≠ w2 then (1 : ℤ) else 0 := by
            simp only [Fintype.sum_prod_type]
    _ = ∑ u : Fin n, ∑ v : Fin n, ∑ w1 : Fin n, ∑ w2 : Fin n,
          if G.Adj u w1 ∧ G.Adj w1 v ∧ G.Adj v w2 ∧ G.Adj w2 u ∧ u ≠ v ∧ w1 ≠ w2 then (1 : ℤ) else 0 := by
            congr 1; ext u; rw [Finset.sum_comm]
    _ = ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then
          (∑ w : Fin n, if G.Adj u w ∧ G.Adj v w then (1 : ℤ) else 0) *
          ((∑ w : Fin n, if G.Adj u w ∧ G.Adj v w then (1 : ℤ) else 0) - 1)
        else 0 := by
            congr 1; ext u; congr 1; ext v
            by_cases huv : u ≠ v
            · rw [if_pos huv]
              set cn : ℤ := ∑ w : Fin n, if G.Adj u w ∧ G.Adj v w then (1 : ℤ) else 0
              have hsq : cn * cn = ∑ w1 : Fin n, ∑ w2 : Fin n,
                  if (G.Adj u w1 ∧ G.Adj v w1) ∧ (G.Adj u w2 ∧ G.Adj v w2) then (1 : ℤ) else 0 := by
                dsimp [cn]
                rw [Finset.sum_mul]
                congr 1; ext w1; rw [Finset.mul_sum]; congr 1; ext w2
                by_cases h1 : G.Adj u w1 ∧ G.Adj v w1 <;> by_cases h2 : G.Adj u w2 ∧ G.Adj v w2 <;> simp [h1, h2]
              have hdiag : cn = ∑ w1 : Fin n, ∑ w2 : Fin n,
                  if (G.Adj u w1 ∧ G.Adj v w1) ∧ (G.Adj u w2 ∧ G.Adj v w2) ∧ w1 = w2 then (1 : ℤ) else 0 := by
                dsimp [cn]; congr 1; ext w1
                rw [Finset.sum_eq_single w1]
                · simp
                · intro w2 _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (mem_univ w1) h
              have hdiff : cn * (cn - 1) = cn * cn - cn := by ring
              rw [hdiff, hsq, hdiag, ← Finset.sum_sub_distrib]
              congr 1; ext w1; rw [← Finset.sum_sub_distrib]; congr 1; ext w2
              by_cases hA : (G.Adj u w1 ∧ G.Adj v w1) ∧ (G.Adj u w2 ∧ G.Adj v w2)
              · rcases hA with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
                by_cases heq : w1 = w2
                · subst heq; simp [h1, h2, h3, h4]
                · simp [h1, h2, h3, h4, h2.symm, h3.symm, huv, heq]
              · have hnot : ¬ (G.Adj u w1 ∧ G.Adj w1 v ∧ G.Adj v w2 ∧ G.Adj w2 u ∧ u ≠ v ∧ w1 ≠ w2) := by
                  intro ⟨h1, h2, h3, h4, _, _⟩
                  exact hA ⟨⟨h1, h2.symm⟩, ⟨h4.symm, h3⟩⟩
                have hnot2 : ¬ ((G.Adj u w1 ∧ G.Adj v w1) ∧ (G.Adj u w2 ∧ G.Adj v w2) ∧ w1 = w2) :=
                  fun ⟨h1, h2, _⟩ => hA ⟨h1, h2⟩
                simp [hA, hnot, hnot2]
            · rw [if_neg huv]
              apply Finset.sum_eq_zero; intro w1 _
              apply Finset.sum_eq_zero; intro w2 _
              simp [huv]

-- Part B.3: Top-5 coefficient formulas for hookPoly G j!
-- Uses: Part A (chi0, chi2, chi3, chi22, chi4, hookChar_*),
--       Part B.1 (diagProd, psum, diagProd_coeff_gt, diagProd_top_coeffs),
--       Part B.2 (lapCharMat, PermInGraph, prod_lapCharMat_*, perm_cycleType_of_card_le_4,
--                 perm_card_two_iff, two_mul_sum_swaps, perm_card_three_iff, three_mul_sum_3cycles,
--                 eight_mul_card_22, four_mul_card_4cycles),
--       Part C (gDeg, gP, gM2, gK3, gT1, gCN, gC4).

private lemma hookPoly_coeff_eq {n : ℕ} (G : SimpleGraph (Fin n)) (j r : ℕ) :
    (hookPoly G j).coeff r =
      ∑ σ : Equiv.Perm (Fin n), hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff r := by
  unfold hookPoly
  rw [Polynomial.finset_sum_coeff]
  congr 1; ext σ
  rw [Polynomial.coeff_C_mul]
  rfl

private lemma card_sdiff_support {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (univ \ σ.support).card = n - σ.support.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]

private lemma prod_lapCharMat_coeff_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (r : ℕ) (h : ¬ PermInGraph G σ ∨ n - σ.support.card < r) :
    (∏ i : Fin n, lapCharMat G i (σ i)).coeff r = 0 := by
  rcases h with hnot | hlt
  · rw [prod_lapCharMat_eq_zero G σ hnot, Polynomial.coeff_zero]
  · by_cases hpg : PermInGraph G σ
    · rw [prod_lapCharMat_eq_diagProd G σ hpg]
      exact diagProd_coeff_gt (univ \ σ.support) (gDeg G) r (by rw [card_sdiff_support]; exact hlt)
    · rw [prod_lapCharMat_eq_zero G σ hpg, Polynomial.coeff_zero]

private lemma psum_univ_eq_gP {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) :
    psum (univ : Finset (Fin n)) (gDeg G) r = gP G r := rfl

private lemma psum_sdiff_pair {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v) (r : ℕ) :
    psum (univ \ ({u, v} : Finset (Fin n))) (gDeg G) r = gP G r - gDeg G u ^ r - gDeg G v ^ r := by
  unfold psum gP
  have h1 := Finset.sum_sdiff (f := fun i => gDeg G i ^ r) (Finset.subset_univ ({u, v} : Finset (Fin n)))
  rw [Finset.sum_pair huv] at h1
  linarith

private lemma psum_sdiff_triple {n : ℕ} (G : SimpleGraph (Fin n)) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (r : ℕ) :
    psum (univ \ ({a, b, c} : Finset (Fin n))) (gDeg G) r =
      gP G r - gDeg G a ^ r - gDeg G b ^ r - gDeg G c ^ r := by
  unfold psum gP
  have h1 := Finset.sum_sdiff (f := fun i => gDeg G i ^ r) (Finset.subset_univ ({a, b, c} : Finset (Fin n)))
  rw [Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_pair hbc] at h1
  linarith

private lemma permInGraph_one {n : ℕ} (G : SimpleGraph (Fin n)) : PermInGraph G 1 := by
  intro i hi; simp at hi

private lemma hookPoly_coeff_gt {n : ℕ} (G : SimpleGraph (Fin n)) (j r : ℕ) (hr : n < r) :
    (hookPoly G j).coeff r = 0 := by
  rw [hookPoly_coeff_eq]
  apply Finset.sum_eq_zero
  intro σ _
  rw [prod_lapCharMat_coeff_eq_zero G σ r (Or.inr (by omega)), mul_zero]

private lemma hookPoly_coeff_n {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (j : ℕ) :
    (hookPoly G j).coeff n = chi0 n j := by
  rw [hookPoly_coeff_eq, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [hookChar_one hn j, prod_lapCharMat_eq_diagProd G 1 (permInGraph_one G)]
    have h1 : (univ \ (1 : Equiv.Perm (Fin n)).support) = (univ : Finset (Fin n)) := by simp
    rw [h1]
    have hc := (diagProd_top_coeffs (univ : Finset (Fin n)) (gDeg G)).1
    rw [Finset.card_fin] at hc
    change chi0 n j * (diagProd univ (gDeg G)).coeff n = chi0 n j
    rw [hc, mul_one]
  · intro σ _ hne
    have hpos : 0 < σ.support.card := by
      by_contra h0
      exact hne ((perm_cycleType_of_card_le_4 σ).1 (by omega))
    rw [prod_lapCharMat_coeff_eq_zero G σ n (Or.inr (by omega)), mul_zero]
  · intro h; exact absurd (mem_univ 1) h

private lemma hookPoly_coeff_n_sub_1 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (j : ℕ) :
    (hookPoly G j).coeff (n - 1) = - chi0 n j * gP G 1 := by
  rw [hookPoly_coeff_eq, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [hookChar_one hn j, prod_lapCharMat_eq_diagProd G 1 (permInGraph_one G)]
    have h1 : (univ \ (1 : Equiv.Perm (Fin n)).support) = (univ : Finset (Fin n)) := by simp
    rw [h1]
    have hc := (diagProd_top_coeffs (univ : Finset (Fin n)) (gDeg G)).2.1 (by simpa using hn)
    rw [Finset.card_fin, psum_univ_eq_gP] at hc
    change chi0 n j * (diagProd univ (gDeg G)).coeff (n - 1) = - chi0 n j * gP G 1
    rw [hc]; ring
  · intro σ _ hne
    have hge2 : 2 ≤ σ.support.card := by
      have h0 : σ.support.card ≠ 0 := fun h => hne ((perm_cycleType_of_card_le_4 σ).1 h)
      have h1 : σ.support.card ≠ 1 := (perm_cycleType_of_card_le_4 σ).2.1
      omega
    have hle : σ.support.card ≤ n := by simpa using Finset.card_le_univ σ.support
    rw [prod_lapCharMat_coeff_eq_zero G σ (n - 1) (Or.inr (by omega)), mul_zero]
  · intro h; exact absurd (mem_univ 1) h

private lemma sum_perm_split_2 {n : ℕ} (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n) → ℤ)
    (hzero : ∀ σ : Equiv.Perm (Fin n), (¬ PermInGraph G σ ∨ 3 ≤ σ.support.card) → f σ = 0) :
    (∑ σ : Equiv.Perm (Fin n), f σ) =
      f 1 + ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ), f σ := by
  set S2 := univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ)
  have h1_not : (1 : Equiv.Perm (Fin n)) ∉ S2 := by
    intro h; have := (Finset.mem_filter.mp h).2.1; simp at this
  rw [← Finset.sum_insert h1_not]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro σ _ hnot
  by_cases hpg : PermInGraph G σ
  · have hne1 : σ ≠ 1 := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
    have hne0 : σ.support.card ≠ 0 := fun h => hne1 ((perm_cycleType_of_card_le_4 σ).1 h)
    have hne1c : σ.support.card ≠ 1 := (perm_cycleType_of_card_le_4 σ).2.1
    have hne2 : σ.support.card ≠ 2 := fun h =>
      hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨mem_univ σ, h, hpg⟩)))
    exact hzero σ (Or.inr (by omega))
  · exact hzero σ (Or.inl hpg)

private lemma sum_perm_split_3 {n : ℕ} (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n) → ℤ)
    (hzero : ∀ σ : Equiv.Perm (Fin n), (¬ PermInGraph G σ ∨ 4 ≤ σ.support.card) → f σ = 0) :
    (∑ σ : Equiv.Perm (Fin n), f σ) =
      f 1 +
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ), f σ) +
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3 ∧ PermInGraph G σ), f σ) := by
  set S2 := univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ)
  set S3 := univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3 ∧ PermInGraph G σ)
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro σ h2 h3
    have := (Finset.mem_filter.mp h2).2.1
    have := (Finset.mem_filter.mp h3).2.1
    omega
  have h1_not : (1 : Equiv.Perm (Fin n)) ∉ S2 ∪ S3 := by
    intro h
    rcases Finset.mem_union.mp h with h2 | h3
    · have := (Finset.mem_filter.mp h2).2.1; simp at this
    · have := (Finset.mem_filter.mp h3).2.1; simp at this
  rw [add_assoc, ← Finset.sum_union hd23, ← Finset.sum_insert h1_not]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro σ _ hnot
  by_cases hpg : PermInGraph G σ
  · have hne1 : σ ≠ 1 := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
    have hne0 : σ.support.card ≠ 0 := fun h => hne1 ((perm_cycleType_of_card_le_4 σ).1 h)
    have hne1c : σ.support.card ≠ 1 := (perm_cycleType_of_card_le_4 σ).2.1
    have hne2 : σ.support.card ≠ 2 := fun h =>
      hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨mem_univ σ, h, hpg⟩)))))
    have hne3 : σ.support.card ≠ 3 := fun h =>
      hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨mem_univ σ, h, hpg⟩)))))
    exact hzero σ (Or.inr (by omega))
  · exact hzero σ (Or.inl hpg)

private lemma sum_perm_split_4 {n : ℕ} (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n) → ℤ)
    (hzero : ∀ σ : Equiv.Perm (Fin n), (¬ PermInGraph G σ ∨ 5 ≤ σ.support.card) → f σ = 0) :
    (∑ σ : Equiv.Perm (Fin n), f σ) =
      f 1 +
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ), f σ) +
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3 ∧ PermInGraph G σ), f σ) +
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2} ∧ PermInGraph G σ), f σ) +
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4} ∧ PermInGraph G σ), f σ) := by
  set S2 := univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ)
  set S3 := univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3 ∧ PermInGraph G σ)
  set S22 := univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2} ∧ PermInGraph G σ)
  set S4 := univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4} ∧ PermInGraph G σ)
  have hcard22 : ∀ σ ∈ S22, σ.support.card = 4 := fun σ h => by
    rw [← Equiv.Perm.sum_cycleType, (Finset.mem_filter.mp h).2.1]; decide
  have hcard4 : ∀ σ ∈ S4, σ.support.card = 4 := fun σ h => by
    rw [← Equiv.Perm.sum_cycleType, (Finset.mem_filter.mp h).2.1]; decide
  have hd22_4 : Disjoint S22 S4 := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.1
    have e2 := (Finset.mem_filter.mp h2).2.1
    rw [e1] at e2; exact absurd e2 (by decide)
  have hd3_4 : Disjoint S3 (S22 ∪ S4) := by
    rw [Finset.disjoint_left]; intro σ h3 h4
    have c3 := (Finset.mem_filter.mp h3).2.1
    rcases Finset.mem_union.mp h4 with h22 | h4c
    · have := hcard22 σ h22; omega
    · have := hcard4 σ h4c; omega
  have hd2_34 : Disjoint S2 (S3 ∪ (S22 ∪ S4)) := by
    rw [Finset.disjoint_left]; intro σ h2 h34
    have c2 := (Finset.mem_filter.mp h2).2.1
    rcases Finset.mem_union.mp h34 with h3 | h4
    · have := (Finset.mem_filter.mp h3).2.1; omega
    · rcases Finset.mem_union.mp h4 with h22 | h4c
      · have := hcard22 σ h22; omega
      · have := hcard4 σ h4c; omega
  have h1_not : (1 : Equiv.Perm (Fin n)) ∉ S2 ∪ (S3 ∪ (S22 ∪ S4)) := by
    intro h
    rcases Finset.mem_union.mp h with h2 | h34
    · have := (Finset.mem_filter.mp h2).2.1; simp at this
    · rcases Finset.mem_union.mp h34 with h3 | h4
      · have := (Finset.mem_filter.mp h3).2.1; simp at this
      · rcases Finset.mem_union.mp h4 with h22 | h4c
        · have := hcard22 1 h22; simp at this
        · have := hcard4 1 h4c; simp at this
  have hmerge : f 1 + (∑ σ ∈ S2, f σ) + (∑ σ ∈ S3, f σ) + (∑ σ ∈ S22, f σ) + (∑ σ ∈ S4, f σ) =
      ∑ σ ∈ insert 1 (S2 ∪ (S3 ∪ (S22 ∪ S4))), f σ := by
    rw [Finset.sum_insert h1_not, Finset.sum_union hd2_34, Finset.sum_union hd3_4,
      Finset.sum_union hd22_4]; ring
  rw [hmerge]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro σ _ hnot
  by_cases hpg : PermInGraph G σ
  · have hne1 : σ ≠ 1 := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
    have hne0 : σ.support.card ≠ 0 := fun h => hne1 ((perm_cycleType_of_card_le_4 σ).1 h)
    have hne1c : σ.support.card ≠ 1 := (perm_cycleType_of_card_le_4 σ).2.1
    have hne2 : σ.support.card ≠ 2 := fun h =>
      hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨mem_univ σ, h, hpg⟩)))))
    have hne3 : σ.support.card ≠ 3 := fun h =>
      hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨mem_univ σ, h, hpg⟩)))))))
    have hne4 : σ.support.card ≠ 4 := by
      intro h4
      rcases (perm_cycleType_of_card_le_4 σ).2.2.2.2 h4 with hc4 | hc22
      · exact hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨mem_univ σ, hc4, hpg⟩)))))))))
      · exact hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨mem_univ σ, hc22, hpg⟩)))))))))
    exact hzero σ (Or.inr (by omega))
  · exact hzero σ (Or.inl hpg)

private lemma hookPoly_coeff_n_sub_2 {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (j : ℕ) :
    2 * (hookPoly G j).coeff (n - 2) =
      chi0 n j * (gP G 1 ^ 2 - gP G 2) + chi2 n j * gP G 1 := by
  rw [hookPoly_coeff_eq, sum_perm_split_2 G]
  · rw [mul_add]
    have ht1 : 2 * (hookChar j (1 : Equiv.Perm (Fin n)) *
        (∏ i : Fin n, lapCharMat G i ((1 : Equiv.Perm (Fin n)) i)).coeff (n - 2)) =
        chi0 n j * (gP G 1 ^ 2 - gP G 2) := by
      rw [hookChar_one (by omega) j, prod_lapCharMat_eq_diagProd G 1 (permInGraph_one G)]
      have h1 : (univ \ (1 : Equiv.Perm (Fin n)).support) = (univ : Finset (Fin n)) := by simp
      rw [h1]
      have hc := (diagProd_top_coeffs (univ : Finset (Fin n)) (gDeg G)).2.2.1 (by simpa using hn)
      rw [Finset.card_fin, psum_univ_eq_gP, psum_univ_eq_gP] at hc
      calc 2 * (chi0 n j * (diagProd univ (gDeg G)).coeff (n - 2))
          = chi0 n j * (2 * (diagProd univ (gDeg G)).coeff (n - 2)) := by ring
        _ = chi0 n j * (gP G 1 ^ 2 - gP G 2) := by rw [hc]
    have ht2 : 2 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ),
        hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 2) = chi2 n j * gP G 1 := by
      rw [two_mul_sum_swaps G _ (fun _ _ => chi2 n j)]
      · have hdeg : ∀ u : Fin n, (∑ v : Fin n, if G.Adj u v then chi2 n j else 0) = chi2 n j * gDeg G u := by
          intro u
          rw [← sum_ind_eq_gDeg, Finset.mul_sum]; congr 1; ext v; unfold ind; split_ifs <;> ring
        simp only [hdeg, ← Finset.mul_sum, gP, pow_one]
      · intro u v huv
        have hne : u ≠ v := G.ne_of_adj huv
        have hct : (Equiv.swap u v).cycleType = {2} := cycleType_swap_eq hne
        have hpg : PermInGraph G (Equiv.swap u v) := by
          intro i hi; rw [Equiv.Perm.support_swap hne] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl; simpa using huv; simpa using huv.symm
        rw [hookChar_cycleType_2 hn j hct, prod_lapCharMat_eq_diagProd G _ hpg]
        have hc := (diagProd_top_coeffs (univ \ (Equiv.swap u v).support) (gDeg G)).1
        rw [card_sdiff_support, Equiv.Perm.support_swap hne, Finset.card_pair hne] at hc
        change chi2 n j * (diagProd (univ \ (Equiv.swap u v).support) (gDeg G)).coeff (n - 2) = chi2 n j
        rw [Equiv.Perm.support_swap hne, hc, mul_one]
    rw [ht1, ht2]
  · intro σ h
    have hle : σ.support.card ≤ n := by simpa using Finset.card_le_univ σ.support
    rw [prod_lapCharMat_coeff_eq_zero G σ (n - 2) (by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega)), mul_zero]

private lemma hookPoly_coeff_n_sub_3 {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (j : ℕ) :
    6 * (hookPoly G j).coeff (n - 3) =
      chi0 n j * (- gP G 1 ^ 3 + 3 * gP G 1 * gP G 2 - 2 * gP G 3) +
      3 * chi2 n j * (- gP G 1 ^ 2 + 2 * gP G 2) +
      2 * chi3 n j * gK3 G := by
  rw [hookPoly_coeff_eq, sum_perm_split_3 G]
  · rw [mul_add, mul_add]
    have ht1 : 6 * (hookChar j (1 : Equiv.Perm (Fin n)) *
        (∏ i : Fin n, lapCharMat G i ((1 : Equiv.Perm (Fin n)) i)).coeff (n - 3)) =
        chi0 n j * (- gP G 1 ^ 3 + 3 * gP G 1 * gP G 2 - 2 * gP G 3) := by
      rw [hookChar_one (by omega) j, prod_lapCharMat_eq_diagProd G 1 (permInGraph_one G)]
      have h1 : (univ \ (1 : Equiv.Perm (Fin n)).support) = (univ : Finset (Fin n)) := by simp
      rw [h1]
      have hc := (diagProd_top_coeffs (univ : Finset (Fin n)) (gDeg G)).2.2.2.1 (by simpa using hn)
      rw [Finset.card_fin, psum_univ_eq_gP, psum_univ_eq_gP, psum_univ_eq_gP] at hc
      calc 6 * (chi0 n j * (diagProd univ (gDeg G)).coeff (n - 3))
          = chi0 n j * (6 * (diagProd univ (gDeg G)).coeff (n - 3)) := by ring
        _ = _ := by rw [hc]
    have ht2 : 6 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ),
        hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 3) =
        3 * chi2 n j * (- gP G 1 ^ 2 + 2 * gP G 2) := by
      rw [show (6 : ℤ) = 3 * 2 from rfl, mul_assoc]
      rw [two_mul_sum_swaps G _ (fun u v => - chi2 n j * (gP G 1 - gDeg G u - gDeg G v))]
      · have hsp : ∀ u v : Fin n,
            (if G.Adj u v then - chi2 n j * (gP G 1 - gDeg G u - gDeg G v) else 0) =
            chi2 n j * (- gP G 1 * ind G u v + gDeg G u * ind G u v + gDeg G v * ind G u v) := by
          intro u v; unfold ind; split_ifs <;> ring
        simp only [hsp, ← Finset.mul_sum, Finset.sum_add_distrib]
        have hs1 : (∑ u : Fin n, ∑ v : Fin n, ind G u v) = gP G 1 := by
          simp only [sum_ind_eq_gDeg, gP, pow_one]
        have hs2 : (∑ u : Fin n, gDeg G u * ∑ v : Fin n, ind G u v) = gP G 2 := by
          simp only [sum_ind_eq_gDeg, gP, pow_two]
        have hs3 : (∑ u : Fin n, ∑ v : Fin n, gDeg G v * ind G u v) = gP G 2 := by
          rw [Finset.sum_comm]; simp only [ind_symm G _ _, ← Finset.mul_sum, sum_ind_eq_gDeg, gP, pow_two]
        rw [hs1, hs2, hs3]; ring
      · intro u v huv
        have hne : u ≠ v := G.ne_of_adj huv
        have hct : (Equiv.swap u v).cycleType = {2} := cycleType_swap_eq hne
        have hpg : PermInGraph G (Equiv.swap u v) := by
          intro i hi; rw [Equiv.Perm.support_swap hne] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl; simpa using huv; simpa using huv.symm
        rw [hookChar_cycleType_2 (by omega) j hct, prod_lapCharMat_eq_diagProd G _ hpg,
          Equiv.Perm.support_swap hne]
        have hcard : (univ \ ({u, v} : Finset (Fin n))).card = n - 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_pair hne]
        have hc := (diagProd_top_coeffs (univ \ ({u, v} : Finset (Fin n))) (gDeg G)).2.1 (by omega)
        rw [hcard, show n - 2 - 1 = n - 3 from by omega, psum_sdiff_pair G hne 1, pow_one, pow_one] at hc
        change chi2 n j * (diagProd (univ \ {u, v}) (gDeg G)).coeff (n - 3) = _
        rw [hc]; ring
    have ht3 : 6 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3 ∧ PermInGraph G σ),
        hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 3) =
        2 * chi3 n j * gK3 G := by
      rw [show (6 : ℤ) = 2 * 3 from rfl, mul_assoc]
      rw [three_mul_sum_3cycles G _ (fun _ _ _ => chi3 n j)]
      · unfold gK3
        have hsp : ∀ a b c : Fin n,
            (if G.Adj a b ∧ G.Adj b c ∧ G.Adj c a then chi3 n j else 0) =
            chi3 n j * (if G.Adj a b ∧ G.Adj b c ∧ G.Adj c a then (1 : ℤ) else 0) := by
          intro a b c; split_ifs <;> ring
        simp only [hsp, ← Finset.mul_sum]; ring
      · intro a b c hab hbc hca
        have h1 : a ≠ b := G.ne_of_adj hab
        have h2 : b ≠ c := G.ne_of_adj hbc
        have h3 : c ≠ a := G.ne_of_adj hca
        have hsc : (mkCycle3 a b c).support.card = 3 := (perm_card_three_iff _).mpr ⟨a, b, c, h1, h2, h3, rfl⟩
        have hct : (mkCycle3 a b c).cycleType = {3} := (perm_cycleType_of_card_le_4 _).2.2.2.1 hsc
        have hpg : PermInGraph G (mkCycle3 a b c) := by
          rcases mkCycle3_apply h1 h2 h3 with ⟨ma, mb, mc, _⟩
          intro i hi; rw [mkCycle3_support h1 h2 h3] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · rw [ma]; exact hab
          · rw [mb]; exact hbc
          · rw [mc]; exact hca
        rw [hookChar_cycleType_3 hn j hct, prod_lapCharMat_eq_diagProd G _ hpg]
        have hc := (diagProd_top_coeffs (univ \ (mkCycle3 a b c).support) (gDeg G)).1
        rw [card_sdiff_support, hsc] at hc
        change chi3 n j * (diagProd (univ \ (mkCycle3 a b c).support) (gDeg G)).coeff (n - 3) = chi3 n j
        rw [hc, mul_one]
    rw [ht1, ht2, ht3]
  · intro σ h
    have hle : σ.support.card ≤ n := by simpa using Finset.card_le_univ σ.support
    rw [prod_lapCharMat_coeff_eq_zero G σ (n - 3) (by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega)), mul_zero]

private lemma hookPoly_coeff_n_sub_4 {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (j : ℕ) :
    24 * (hookPoly G j).coeff (n - 4) =
      chi0 n j * (gP G 1 ^ 4 - 6 * gP G 1 ^ 2 * gP G 2 + 3 * gP G 2 ^ 2 +
        8 * gP G 1 * gP G 3 - 6 * gP G 4) +
      6 * chi2 n j * (gP G 1 ^ 3 - 5 * gP G 1 * gP G 2 + 4 * gP G 3 + 2 * gM2 G) +
      8 * chi3 n j * (- gP G 1 * gK3 G + gT1 G) +
      3 * chi22 n j * (gP G 1 ^ 2 - 4 * gP G 2 + 2 * gP G 1) +
      6 * chi4 n j * gC4 G := by
  rw [hookPoly_coeff_eq, sum_perm_split_4 G]
  · rw [mul_add, mul_add, mul_add, mul_add]
    have ht1 : 24 * (hookChar j (1 : Equiv.Perm (Fin n)) *
        (∏ i : Fin n, lapCharMat G i ((1 : Equiv.Perm (Fin n)) i)).coeff (n - 4)) =
        chi0 n j * (gP G 1 ^ 4 - 6 * gP G 1 ^ 2 * gP G 2 + 3 * gP G 2 ^ 2 +
          8 * gP G 1 * gP G 3 - 6 * gP G 4) := by
      rw [hookChar_one (by omega) j, prod_lapCharMat_eq_diagProd G 1 (permInGraph_one G)]
      have h1 : (univ \ (1 : Equiv.Perm (Fin n)).support) = (univ : Finset (Fin n)) := by simp
      rw [h1]
      have hc := (diagProd_top_coeffs (univ : Finset (Fin n)) (gDeg G)).2.2.2.2 (by simpa using hn)
      rw [Finset.card_fin, psum_univ_eq_gP, psum_univ_eq_gP, psum_univ_eq_gP, psum_univ_eq_gP] at hc
      calc 24 * (chi0 n j * (diagProd univ (gDeg G)).coeff (n - 4))
          = chi0 n j * (24 * (diagProd univ (gDeg G)).coeff (n - 4)) := by ring
        _ = _ := by rw [hc]
    have ht2 : 24 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ),
        hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 4) =
        6 * chi2 n j * (gP G 1 ^ 3 - 5 * gP G 1 * gP G 2 + 4 * gP G 3 + 2 * gM2 G) := by
      have hpull : 24 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ),
          hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 4) =
          6 * (2 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2 ∧ PermInGraph G σ),
            (2 * (hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 4)))) := by
        rw [← Finset.mul_sum]; ring
      rw [hpull]
      rw [two_mul_sum_swaps G _ (fun u v => chi2 n j *
        ((gP G 1 - gDeg G u - gDeg G v) ^ 2 - (gP G 2 - gDeg G u ^ 2 - gDeg G v ^ 2)))]
      · have hsp : ∀ u v : Fin n,
            (if G.Adj u v then chi2 n j *
              ((gP G 1 - gDeg G u - gDeg G v) ^ 2 - (gP G 2 - gDeg G u ^ 2 - gDeg G v ^ 2)) else 0) =
            chi2 n j * ((gP G 1 ^ 2 - gP G 2) * ind G u v - 2 * gP G 1 * (gDeg G u * ind G u v) -
              2 * gP G 1 * (gDeg G v * ind G u v) + 2 * (gDeg G u ^ 2 * ind G u v) +
              2 * (gDeg G v ^ 2 * ind G u v) + 2 * (if G.Adj u v then gDeg G u * gDeg G v else 0)) := by
          intro u v; unfold ind; split_ifs <;> ring
        have houter : (∑ u : Fin n, ∑ v : Fin n,
            if G.Adj u v then chi2 n j *
              ((gP G 1 - gDeg G u - gDeg G v) ^ 2 - (gP G 2 - gDeg G u ^ 2 - gDeg G v ^ 2)) else 0) =
            chi2 n j * ∑ u : Fin n, ∑ v : Fin n,
              ((gP G 1 ^ 2 - gP G 2) * ind G u v - 2 * gP G 1 * (gDeg G u * ind G u v) -
               2 * gP G 1 * (gDeg G v * ind G u v) + 2 * (gDeg G u ^ 2 * ind G u v) +
               2 * (gDeg G v ^ 2 * ind G u v) + 2 * (if G.Adj u v then gDeg G u * gDeg G v else 0)) := by
          simp only [hsp, ← Finset.mul_sum]
        rw [houter]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have s1 : (∑ u : Fin n, ∑ v : Fin n, (gP G 1 ^ 2 - gP G 2) * ind G u v) = (gP G 1 ^ 2 - gP G 2) * gP G 1 := by
          simp only [← Finset.mul_sum, sum_ind_eq_gDeg, gP, pow_one]
        have s2a : (∑ u : Fin n, ∑ v : Fin n, 2 * gP G 1 * (gDeg G u * ind G u v)) = 2 * gP G 1 * gP G 2 := by
          simp only [← Finset.mul_sum, sum_ind_eq_gDeg, gP, pow_two]
        have s2b : (∑ u : Fin n, ∑ v : Fin n, 2 * gP G 1 * (gDeg G v * ind G u v)) = 2 * gP G 1 * gP G 2 := by
          simp only [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; simp only [ind_symm G _ _, ← Finset.mul_sum, sum_ind_eq_gDeg, gP, pow_two]
        have s3a : (∑ u : Fin n, ∑ v : Fin n, 2 * (gDeg G u ^ 2 * ind G u v)) = 2 * gP G 3 := by
          simp only [← Finset.mul_sum, sum_ind_eq_gDeg, gP]; rfl
        have s3b : (∑ u : Fin n, ∑ v : Fin n, 2 * (gDeg G v ^ 2 * ind G u v)) = 2 * gP G 3 := by
          simp only [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; simp only [ind_symm G _ _, ← Finset.mul_sum, sum_ind_eq_gDeg, gP]; rfl
        have sm2 : (∑ u : Fin n, ∑ v : Fin n, 2 * (if G.Adj u v then gDeg G u * gDeg G v else 0)) = 2 * gM2 G := by
          simp only [← Finset.mul_sum]; rfl
        rw [s1, s2a, s2b, s3a, s3b, sm2]; ring
      · intro u v huv
        have hne : u ≠ v := G.ne_of_adj huv
        have hct : (Equiv.swap u v).cycleType = {2} := cycleType_swap_eq hne
        have hpg : PermInGraph G (Equiv.swap u v) := by
          intro i hi; rw [Equiv.Perm.support_swap hne] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl; simpa using huv; simpa using huv.symm
        rw [hookChar_cycleType_2 (by omega) j hct, prod_lapCharMat_eq_diagProd G _ hpg,
          Equiv.Perm.support_swap hne]
        have hcard : (univ \ ({u, v} : Finset (Fin n))).card = n - 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_pair hne]
        have hc := (diagProd_top_coeffs (univ \ ({u, v} : Finset (Fin n))) (gDeg G)).2.2.1 (by omega)
        rw [hcard, show n - 2 - 2 = n - 4 from by omega, psum_sdiff_pair G hne 1,
          psum_sdiff_pair G hne 2, pow_one, pow_one] at hc
        calc 2 * (chi2 n j * (diagProd (univ \ {u, v}) (gDeg G)).coeff (n - 4))
            = chi2 n j * (2 * (diagProd (univ \ {u, v}) (gDeg G)).coeff (n - 4)) := by ring
          _ = _ := by rw [hc]
    have ht3 : 24 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3 ∧ PermInGraph G σ),
        hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 4) =
        8 * chi3 n j * (- gP G 1 * gK3 G + gT1 G) := by
      rw [show (24 : ℤ) = 8 * 3 from rfl, mul_assoc]
      rw [three_mul_sum_3cycles G _ (fun a b c =>
        - chi3 n j * (gP G 1 - gDeg G a - gDeg G b - gDeg G c))]
      · have hsp : ∀ a b c : Fin n,
            (if G.Adj a b ∧ G.Adj b c ∧ G.Adj c a then
              - chi3 n j * (gP G 1 - gDeg G a - gDeg G b - gDeg G c) else 0) =
            chi3 n j * (- gP G 1 * (if G.Adj a b ∧ G.Adj b c ∧ G.Adj c a then (1 : ℤ) else 0) +
              (if G.Adj a b ∧ G.Adj b c ∧ G.Adj c a then gDeg G a + gDeg G b + gDeg G c else 0)) := by
          intro a b c; split_ifs <;> ring
        simp only [hsp, ← Finset.mul_sum, Finset.sum_add_distrib]
        change 8 * (chi3 n j * (- gP G 1 * gK3 G + gT1 G)) = _; ring
      · intro a b c hab hbc hca
        have h1 : a ≠ b := G.ne_of_adj hab
        have h2 : b ≠ c := G.ne_of_adj hbc
        have h3 : c ≠ a := G.ne_of_adj hca
        have hsc : (mkCycle3 a b c).support.card = 3 := (perm_card_three_iff _).mpr ⟨a, b, c, h1, h2, h3, rfl⟩
        have hct : (mkCycle3 a b c).cycleType = {3} := (perm_cycleType_of_card_le_4 _).2.2.2.1 hsc
        have hpg : PermInGraph G (mkCycle3 a b c) := by
          rcases mkCycle3_apply h1 h2 h3 with ⟨ma, mb, mc, _⟩
          intro i hi; rw [mkCycle3_support h1 h2 h3] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · rw [ma]; exact hab
          · rw [mb]; exact hbc
          · rw [mc]; exact hca
        rw [hookChar_cycleType_3 (by omega) j hct, prod_lapCharMat_eq_diagProd G _ hpg,
          mkCycle3_support h1 h2 h3]
        have hcard : (univ \ ({a, b, c} : Finset (Fin n))).card = n - 3 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin,
            Finset.card_insert_of_notMem (by simp [h1, h3.symm]), Finset.card_pair h2]
        have hc := (diagProd_top_coeffs (univ \ ({a, b, c} : Finset (Fin n))) (gDeg G)).2.1 (by omega)
        rw [hcard, show n - 3 - 1 = n - 4 from by omega, psum_sdiff_triple G h1 h2 h3 1,
          pow_one, pow_one, pow_one] at hc
        change chi3 n j * (diagProd (univ \ {a, b, c}) (gDeg G)).coeff (n - 4) = _
        rw [hc]; ring
    have ht22 : 24 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2} ∧ PermInGraph G σ),
        hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 4) =
        3 * chi22 n j * (gP G 1 ^ 2 - 4 * gP G 2 + 2 * gP G 1) := by
      have hconst : ∀ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2} ∧ PermInGraph G σ),
          hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 4) = chi22 n j := by
        intro σ hσ
        rcases (Finset.mem_filter.mp hσ).2 with ⟨hct, hpg⟩
        have hsc : σ.support.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hct]; decide
        rw [hookChar_cycleType_22 hn j hct, prod_lapCharMat_eq_diagProd G σ hpg]
        have hc := (diagProd_top_coeffs (univ \ σ.support) (gDeg G)).1
        rw [card_sdiff_support, hsc] at hc
        change chi22 n j * (diagProd (univ \ σ.support) (gDeg G)).coeff (n - 4) = chi22 n j
        rw [hc, mul_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have h8 := eight_mul_card_22 G
      have hp1 : (∑ v : Fin n, gDeg G v) = gP G 1 := by simp [gP]
      have hp2 : (∑ v : Fin n, gDeg G v ^ 2) = gP G 2 := rfl
      rw [hp1, hp2] at h8
      calc 24 * (((univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2} ∧ PermInGraph G σ)).card : ℤ) * chi22 n j)
          = 3 * chi22 n j * (8 * ((univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2} ∧ PermInGraph G σ)).card : ℤ)) := by ring
        _ = 3 * chi22 n j * (gP G 1 ^ 2 - 4 * gP G 2 + 2 * gP G 1) := by rw [h8]
    have ht4 : 24 * ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4} ∧ PermInGraph G σ),
        hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 4) =
        6 * chi4 n j * gC4 G := by
      have hconst : ∀ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4} ∧ PermInGraph G σ),
          hookChar j σ * (∏ i : Fin n, lapCharMat G i (σ i)).coeff (n - 4) = chi4 n j := by
        intro σ hσ
        rcases (Finset.mem_filter.mp hσ).2 with ⟨hct, hpg⟩
        have hsc : σ.support.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hct]; decide
        rw [hookChar_cycleType_4 hn j hct, prod_lapCharMat_eq_diagProd G σ hpg]
        have hc := (diagProd_top_coeffs (univ \ σ.support) (gDeg G)).1
        rw [card_sdiff_support, hsc] at hc
        change chi4 n j * (diagProd (univ \ σ.support) (gDeg G)).coeff (n - 4) = chi4 n j
        rw [hc, mul_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have h4 := four_mul_card_4cycles G
      change 4 * _ = gC4 G at h4
      calc 24 * (((univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4} ∧ PermInGraph G σ)).card : ℤ) * chi4 n j)
          = 6 * chi4 n j * (4 * ((univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4} ∧ PermInGraph G σ)).card : ℤ)) := by ring
        _ = 6 * chi4 n j * gC4 G := by rw [h4]
    rw [ht1, ht2, ht3, ht22, ht4]
  · intro σ h
    have hle : σ.support.card ≤ n := by simpa using Finset.card_le_univ σ.support
    rw [prod_lapCharMat_coeff_eq_zero G σ (n - 4) (by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega)), mul_zero]

private structure GraphInv where
  e : Int
  s2 : Int
  s3 : Int
  k3 : Int
  s4 : Int
  m2 : Int
  t1 : Int
  c4 : Int
  deriving DecidableEq

private def canonEdges (idx : Fin 46) : List (Fin 10 × Fin 10) :=
  match idx.val with
  | 0 => []
  | 1 => [(0, 1)]
  | 2 => [(0, 1), (0, 2)]
  | 3 => [(0, 1), (2, 3)]
  | 4 => [(0, 1), (0, 2), (1, 2)]
  | 5 => [(0, 1), (0, 2), (0, 3)]
  | 6 => [(0, 1), (0, 2), (1, 3)]
  | 7 => [(0, 1), (0, 2), (3, 4)]
  | 8 => [(0, 1), (2, 3), (4, 5)]
  | 9 => [(0, 1), (0, 2), (0, 3), (1, 2)]
  | 10 => [(0, 1), (0, 2), (1, 2), (3, 4)]
  | 11 => [(0, 1), (0, 2), (0, 3), (0, 4)]
  | 12 => [(0, 1), (0, 2), (0, 3), (1, 4)]
  | 13 => [(0, 1), (0, 2), (0, 3), (4, 5)]
  | 14 => [(0, 1), (0, 2), (1, 3), (2, 3)]
  | 15 => [(0, 1), (0, 2), (1, 3), (2, 4)]
  | 16 => [(0, 1), (0, 2), (1, 3), (4, 5)]
  | 17 => [(0, 1), (0, 2), (3, 4), (3, 5)]
  | 18 => [(0, 1), (0, 2), (3, 4), (5, 6)]
  | 19 => [(0, 1), (2, 3), (4, 5), (6, 7)]
  | 20 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
  | 21 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2)]
  | 22 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)]
  | 23 => [(0, 1), (0, 2), (0, 3), (1, 2), (3, 4)]
  | 24 => [(0, 1), (0, 2), (0, 3), (1, 2), (4, 5)]
  | 25 => [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5)]
  | 26 => [(0, 1), (0, 2), (1, 2), (3, 4), (5, 6)]
  | 27 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]
  | 28 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5)]
  | 29 => [(0, 1), (0, 2), (0, 3), (0, 4), (5, 6)]
  | 30 => [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4)]
  | 31 => [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]
  | 32 => [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5)]
  | 33 => [(0, 1), (0, 2), (0, 3), (1, 4), (4, 5)]
  | 34 => [(0, 1), (0, 2), (0, 3), (1, 4), (5, 6)]
  | 35 => [(0, 1), (0, 2), (0, 3), (4, 5), (4, 6)]
  | 36 => [(0, 1), (0, 2), (0, 3), (4, 5), (6, 7)]
  | 37 => [(0, 1), (0, 2), (1, 3), (2, 3), (4, 5)]
  | 38 => [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)]
  | 39 => [(0, 1), (0, 2), (1, 3), (2, 4), (3, 5)]
  | 40 => [(0, 1), (0, 2), (1, 3), (2, 4), (5, 6)]
  | 41 => [(0, 1), (0, 2), (1, 3), (4, 5), (4, 6)]
  | 42 => [(0, 1), (0, 2), (1, 3), (4, 5), (6, 7)]
  | 43 => [(0, 1), (0, 2), (3, 4), (3, 5), (6, 7)]
  | 44 => [(0, 1), (0, 2), (3, 4), (5, 6), (7, 8)]
  | 45 => [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]
  | _ => []

private def canonActive (idx : Fin 46) : Nat :=
  match idx.val with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 3
  | 5 => 4
  | 6 => 4
  | 7 => 5
  | 8 => 6
  | 9 => 4
  | 10 => 5
  | 11 => 5
  | 12 => 5
  | 13 => 6
  | 14 => 4
  | 15 => 5
  | 16 => 6
  | 17 => 6
  | 18 => 7
  | 19 => 8
  | 20 => 4
  | 21 => 5
  | 22 => 5
  | 23 => 5
  | 24 => 6
  | 25 => 6
  | 26 => 7
  | 27 => 6
  | 28 => 6
  | 29 => 7
  | 30 => 5
  | 31 => 6
  | 32 => 6
  | 33 => 6
  | 34 => 7
  | 35 => 7
  | 36 => 8
  | 37 => 6
  | 38 => 5
  | 39 => 6
  | 40 => 7
  | 41 => 7
  | 42 => 8
  | 43 => 8
  | 44 => 9
  | 45 => 10
  | _ => 0

private def canonInv (idx : Fin 46) : GraphInv :=
  match idx.val with
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨1, 2, 2, 0, 2, 1, 0, 0⟩
  | 2 => ⟨2, 6, 10, 0, 18, 4, 0, 0⟩
  | 3 => ⟨2, 4, 4, 0, 4, 2, 0, 0⟩
  | 4 => ⟨3, 12, 24, 1, 48, 12, 6, 0⟩
  | 5 => ⟨3, 12, 30, 0, 84, 9, 0, 0⟩
  | 6 => ⟨3, 10, 18, 0, 34, 8, 0, 0⟩
  | 7 => ⟨3, 8, 12, 0, 20, 5, 0, 0⟩
  | 8 => ⟨3, 6, 6, 0, 6, 3, 0, 0⟩
  | 9 => ⟨4, 18, 44, 1, 114, 19, 7, 0⟩
  | 10 => ⟨4, 14, 26, 1, 50, 13, 6, 0⟩
  | 11 => ⟨4, 20, 68, 0, 260, 16, 0, 0⟩
  | 12 => ⟨4, 16, 38, 0, 100, 14, 0, 0⟩
  | 13 => ⟨4, 14, 32, 0, 86, 10, 0, 0⟩
  | 14 => ⟨4, 16, 32, 0, 64, 16, 0, 1⟩
  | 15 => ⟨4, 14, 26, 0, 50, 12, 0, 0⟩
  | 16 => ⟨4, 12, 20, 0, 36, 9, 0, 0⟩
  | 17 => ⟨4, 12, 20, 0, 36, 8, 0, 0⟩
  | 18 => ⟨4, 10, 14, 0, 22, 6, 0, 0⟩
  | 19 => ⟨4, 8, 8, 0, 8, 4, 0, 0⟩
  | 20 => ⟨5, 26, 70, 2, 194, 33, 16, 1⟩
  | 21 => ⟨5, 26, 82, 1, 290, 28, 8, 0⟩
  | 22 => ⟨5, 24, 64, 1, 180, 27, 8, 0⟩
  | 23 => ⟨5, 22, 52, 1, 130, 24, 7, 0⟩
  | 24 => ⟨5, 20, 46, 1, 116, 20, 7, 0⟩
  | 25 => ⟨5, 18, 34, 1, 66, 16, 6, 0⟩
  | 26 => ⟨5, 16, 28, 1, 52, 14, 6, 0⟩
  | 27 => ⟨5, 30, 130, 0, 630, 25, 0, 0⟩
  | 28 => ⟨5, 24, 76, 0, 276, 22, 0, 0⟩
  | 29 => ⟨5, 22, 70, 0, 262, 17, 0, 0⟩
  | 30 => ⟨5, 22, 52, 0, 130, 23, 0, 1⟩
  | 31 => ⟨5, 22, 58, 0, 166, 21, 0, 0⟩
  | 32 => ⟨5, 20, 46, 0, 116, 19, 0, 0⟩
  | 33 => ⟨5, 20, 46, 0, 116, 18, 0, 0⟩
  | 34 => ⟨5, 18, 40, 0, 102, 15, 0, 0⟩
  | 35 => ⟨5, 18, 40, 0, 102, 13, 0, 0⟩
  | 36 => ⟨5, 16, 34, 0, 88, 11, 0, 0⟩
  | 37 => ⟨5, 18, 34, 0, 66, 17, 0, 1⟩
  | 38 => ⟨5, 20, 40, 0, 80, 20, 0, 0⟩
  | 39 => ⟨5, 18, 34, 0, 66, 16, 0, 0⟩
  | 40 => ⟨5, 16, 28, 0, 52, 13, 0, 0⟩
  | 41 => ⟨5, 16, 28, 0, 52, 12, 0, 0⟩
  | 42 => ⟨5, 14, 22, 0, 38, 10, 0, 0⟩
  | 43 => ⟨5, 14, 22, 0, 38, 9, 0, 0⟩
  | 44 => ⟨5, 12, 16, 0, 24, 7, 0, 0⟩
  | 45 => ⟨5, 10, 10, 0, 10, 5, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def edgeListAdj (es : List (Fin 10 × Fin 10)) (u v : Fin 10) : Bool :=
  es.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private def canonAdj (idx : Fin 46) (u v : Fin 10) : Bool :=
  edgeListAdj (canonEdges idx) u v

private def applyPerm (p : List (Fin 10)) (x : Fin 10) : Fin 10 := p.getD x.val x

private def transLookup (idx a b : Nat) : Option (Nat × List (Fin 10) × List (Fin 10)) :=
  match idx, a, b with
  | 0, 0, 1 => some (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 1, 0, 2 => some (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 1, 1, 2 => some (2, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9], [1, 0, 2, 3, 4, 5, 6, 7, 8, 9])
  | 1, 2, 3 => some (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 2, 1, 2 => some (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 2, 0, 3 => some (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 2, 1, 3 => some (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 2, 2, 3 => some (6, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9])
  | 2, 3, 4 => some (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 3, 0, 2 => some (6, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9])
  | 3, 0, 3 => some (6, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 3, 1, 2, 4, 5, 6, 7, 8, 9])
  | 3, 1, 2 => some (6, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9], [1, 2, 0, 3, 4, 5, 6, 7, 8, 9])
  | 3, 1, 3 => some (6, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9], [1, 3, 0, 2, 4, 5, 6, 7, 8, 9])
  | 3, 0, 4 => some (7, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9], [0, 1, 4, 2, 3, 5, 6, 7, 8, 9])
  | 3, 1, 4 => some (7, [1, 0, 3, 4, 2, 5, 6, 7, 8, 9], [1, 0, 4, 2, 3, 5, 6, 7, 8, 9])
  | 3, 2, 4 => some (7, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9], [2, 3, 4, 0, 1, 5, 6, 7, 8, 9])
  | 3, 3, 4 => some (7, [3, 4, 1, 0, 2, 5, 6, 7, 8, 9], [3, 2, 4, 0, 1, 5, 6, 7, 8, 9])
  | 3, 4, 5 => some (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 4, 0, 3 => some (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 4, 1, 3 => some (9, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9], [1, 0, 2, 3, 4, 5, 6, 7, 8, 9])
  | 4, 2, 3 => some (9, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9], [2, 0, 1, 3, 4, 5, 6, 7, 8, 9])
  | 4, 3, 4 => some (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 5, 1, 2 => some (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 5, 1, 3 => some (9, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9])
  | 5, 2, 3 => some (9, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9], [0, 2, 3, 1, 4, 5, 6, 7, 8, 9])
  | 5, 0, 4 => some (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 5, 1, 4 => some (12, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 5, 2, 4 => some (12, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9])
  | 5, 3, 4 => some (12, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 3, 1, 2, 4, 5, 6, 7, 8, 9])
  | 5, 4, 5 => some (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 6, 0, 3 => some (9, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9])
  | 6, 1, 2 => some (9, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9], [1, 0, 2, 3, 4, 5, 6, 7, 8, 9])
  | 6, 2, 3 => some (14, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 6, 0, 4 => some (12, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], [0, 1, 2, 4, 3, 5, 6, 7, 8, 9])
  | 6, 1, 4 => some (12, [1, 0, 4, 2, 3, 5, 6, 7, 8, 9], [1, 0, 3, 4, 2, 5, 6, 7, 8, 9])
  | 6, 2, 4 => some (15, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 6, 3, 4 => some (15, [1, 0, 3, 2, 4, 5, 6, 7, 8, 9], [1, 0, 3, 2, 4, 5, 6, 7, 8, 9])
  | 6, 4, 5 => some (16, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 7, 0, 3 => some (12, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 3, 1, 2, 4, 5, 6, 7, 8, 9])
  | 7, 0, 4 => some (12, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9], [0, 4, 1, 2, 3, 5, 6, 7, 8, 9])
  | 7, 1, 2 => some (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 7, 1, 3 => some (15, [1, 0, 3, 2, 4, 5, 6, 7, 8, 9], [1, 0, 3, 2, 4, 5, 6, 7, 8, 9])
  | 7, 1, 4 => some (15, [1, 0, 3, 4, 2, 5, 6, 7, 8, 9], [1, 0, 4, 2, 3, 5, 6, 7, 8, 9])
  | 7, 2, 3 => some (15, [1, 3, 0, 2, 4, 5, 6, 7, 8, 9], [2, 0, 3, 1, 4, 5, 6, 7, 8, 9])
  | 7, 2, 4 => some (15, [1, 3, 0, 4, 2, 5, 6, 7, 8, 9], [2, 0, 4, 1, 3, 5, 6, 7, 8, 9])
  | 7, 0, 5 => some (13, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9], [0, 1, 2, 5, 3, 4, 6, 7, 8, 9])
  | 7, 1, 5 => some (16, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9], [0, 1, 2, 5, 3, 4, 6, 7, 8, 9])
  | 7, 2, 5 => some (16, [0, 2, 1, 4, 5, 3, 6, 7, 8, 9], [0, 2, 1, 5, 3, 4, 6, 7, 8, 9])
  | 7, 3, 5 => some (17, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 7, 4, 5 => some (17, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], [0, 1, 2, 4, 3, 5, 6, 7, 8, 9])
  | 7, 5, 6 => some (18, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 8, 0, 2 => some (16, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9])
  | 8, 0, 3 => some (16, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 3, 1, 2, 4, 5, 6, 7, 8, 9])
  | 8, 0, 4 => some (16, [0, 2, 4, 5, 1, 3, 6, 7, 8, 9], [0, 4, 1, 5, 2, 3, 6, 7, 8, 9])
  | 8, 0, 5 => some (16, [0, 2, 4, 5, 3, 1, 6, 7, 8, 9], [0, 5, 1, 4, 2, 3, 6, 7, 8, 9])
  | 8, 1, 2 => some (16, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9], [1, 2, 0, 3, 4, 5, 6, 7, 8, 9])
  | 8, 1, 3 => some (16, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9], [1, 3, 0, 2, 4, 5, 6, 7, 8, 9])
  | 8, 1, 4 => some (16, [2, 0, 4, 5, 1, 3, 6, 7, 8, 9], [1, 4, 0, 5, 2, 3, 6, 7, 8, 9])
  | 8, 1, 5 => some (16, [2, 0, 4, 5, 3, 1, 6, 7, 8, 9], [1, 5, 0, 4, 2, 3, 6, 7, 8, 9])
  | 8, 2, 4 => some (16, [4, 5, 0, 2, 1, 3, 6, 7, 8, 9], [2, 4, 3, 5, 0, 1, 6, 7, 8, 9])
  | 8, 2, 5 => some (16, [4, 5, 0, 2, 3, 1, 6, 7, 8, 9], [2, 5, 3, 4, 0, 1, 6, 7, 8, 9])
  | 8, 3, 4 => some (16, [4, 5, 2, 0, 1, 3, 6, 7, 8, 9], [3, 4, 2, 5, 0, 1, 6, 7, 8, 9])
  | 8, 3, 5 => some (16, [4, 5, 2, 0, 3, 1, 6, 7, 8, 9], [3, 5, 2, 4, 0, 1, 6, 7, 8, 9])
  | 8, 0, 6 => some (18, [0, 1, 3, 4, 5, 6, 2, 7, 8, 9], [0, 1, 6, 2, 3, 4, 5, 7, 8, 9])
  | 8, 1, 6 => some (18, [1, 0, 3, 4, 5, 6, 2, 7, 8, 9], [1, 0, 6, 2, 3, 4, 5, 7, 8, 9])
  | 8, 2, 6 => some (18, [3, 4, 0, 1, 5, 6, 2, 7, 8, 9], [2, 3, 6, 0, 1, 4, 5, 7, 8, 9])
  | 8, 3, 6 => some (18, [3, 4, 1, 0, 5, 6, 2, 7, 8, 9], [3, 2, 6, 0, 1, 4, 5, 7, 8, 9])
  | 8, 4, 6 => some (18, [3, 4, 5, 6, 0, 1, 2, 7, 8, 9], [4, 5, 6, 0, 1, 2, 3, 7, 8, 9])
  | 8, 5, 6 => some (18, [3, 4, 5, 6, 1, 0, 2, 7, 8, 9], [5, 4, 6, 0, 1, 2, 3, 7, 8, 9])
  | 8, 6, 7 => some (19, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 9, 1, 3 => some (20, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 9, 2, 3 => some (20, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9])
  | 9, 0, 4 => some (21, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 9, 1, 4 => some (22, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 9, 2, 4 => some (22, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9])
  | 9, 3, 4 => some (23, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 9, 4, 5 => some (24, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 10, 0, 3 => some (23, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 10, 0, 4 => some (23, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], [0, 1, 2, 4, 3, 5, 6, 7, 8, 9])
  | 10, 1, 3 => some (23, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9], [1, 0, 2, 3, 4, 5, 6, 7, 8, 9])
  | 10, 1, 4 => some (23, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9], [1, 0, 2, 4, 3, 5, 6, 7, 8, 9])
  | 10, 2, 3 => some (23, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9], [2, 0, 1, 3, 4, 5, 6, 7, 8, 9])
  | 10, 2, 4 => some (23, [1, 2, 0, 4, 3, 5, 6, 7, 8, 9], [2, 0, 1, 4, 3, 5, 6, 7, 8, 9])
  | 10, 0, 5 => some (24, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9], [0, 1, 2, 5, 3, 4, 6, 7, 8, 9])
  | 10, 1, 5 => some (24, [1, 0, 2, 4, 5, 3, 6, 7, 8, 9], [1, 0, 2, 5, 3, 4, 6, 7, 8, 9])
  | 10, 2, 5 => some (24, [1, 2, 0, 4, 5, 3, 6, 7, 8, 9], [2, 0, 1, 5, 3, 4, 6, 7, 8, 9])
  | 10, 3, 5 => some (25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 10, 4, 5 => some (25, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], [0, 1, 2, 4, 3, 5, 6, 7, 8, 9])
  | 10, 5, 6 => some (26, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 11, 1, 2 => some (21, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 11, 1, 3 => some (21, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9])
  | 11, 1, 4 => some (21, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9], [0, 1, 4, 2, 3, 5, 6, 7, 8, 9])
  | 11, 2, 3 => some (21, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9], [0, 2, 3, 1, 4, 5, 6, 7, 8, 9])
  | 11, 2, 4 => some (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9], [0, 2, 4, 1, 3, 5, 6, 7, 8, 9])
  | 11, 3, 4 => some (21, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9], [0, 3, 4, 1, 2, 5, 6, 7, 8, 9])
  | 11, 0, 5 => some (27, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 11, 1, 5 => some (28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 11, 2, 5 => some (28, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9])
  | 11, 3, 5 => some (28, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 3, 1, 2, 4, 5, 6, 7, 8, 9])
  | 11, 4, 5 => some (28, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9], [0, 4, 1, 2, 3, 5, 6, 7, 8, 9])
  | 11, 5, 6 => some (29, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 12, 0, 4 => some (21, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9], [0, 1, 4, 2, 3, 5, 6, 7, 8, 9])
  | 12, 1, 2 => some (22, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 12, 1, 3 => some (22, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9])
  | 12, 2, 3 => some (23, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9], [0, 2, 3, 1, 4, 5, 6, 7, 8, 9])
  | 12, 2, 4 => some (30, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 12, 3, 4 => some (30, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9])
  | 12, 0, 5 => some (28, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9])
  | 12, 1, 5 => some (31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 12, 2, 5 => some (32, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 12, 3, 5 => some (32, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9])
  | 12, 4, 5 => some (33, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 12, 5, 6 => some (34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 13, 0, 4 => some (28, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9], [0, 4, 1, 2, 3, 5, 6, 7, 8, 9])
  | 13, 0, 5 => some (28, [0, 2, 3, 4, 5, 1, 6, 7, 8, 9], [0, 5, 1, 2, 3, 4, 6, 7, 8, 9])
  | 13, 1, 2 => some (24, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 13, 1, 3 => some (24, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9])
  | 13, 1, 4 => some (33, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 13, 1, 5 => some (33, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9])
  | 13, 2, 3 => some (24, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9], [0, 2, 3, 1, 4, 5, 6, 7, 8, 9])
  | 13, 2, 4 => some (33, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9])
  | 13, 2, 5 => some (33, [0, 2, 1, 3, 5, 4, 6, 7, 8, 9], [0, 2, 1, 3, 5, 4, 6, 7, 8, 9])
  | 13, 3, 4 => some (33, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 3, 1, 2, 4, 5, 6, 7, 8, 9])
  | 13, 3, 5 => some (33, [0, 2, 3, 1, 5, 4, 6, 7, 8, 9], [0, 3, 1, 2, 5, 4, 6, 7, 8, 9])
  | 13, 0, 6 => some (29, [0, 1, 2, 3, 5, 6, 4, 7, 8, 9], [0, 1, 2, 3, 6, 4, 5, 7, 8, 9])
  | 13, 1, 6 => some (34, [0, 1, 2, 3, 5, 6, 4, 7, 8, 9], [0, 1, 2, 3, 6, 4, 5, 7, 8, 9])
  | 13, 2, 6 => some (34, [0, 2, 1, 3, 5, 6, 4, 7, 8, 9], [0, 2, 1, 3, 6, 4, 5, 7, 8, 9])
  | 13, 3, 6 => some (34, [0, 2, 3, 1, 5, 6, 4, 7, 8, 9], [0, 3, 1, 2, 6, 4, 5, 7, 8, 9])
  | 13, 4, 6 => some (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 13, 5, 6 => some (35, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9])
  | 13, 6, 7 => some (36, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 14, 0, 3 => some (20, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 3, 1, 2, 4, 5, 6, 7, 8, 9])
  | 14, 1, 2 => some (20, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9], [1, 2, 0, 3, 4, 5, 6, 7, 8, 9])
  | 14, 0, 4 => some (30, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], [0, 1, 2, 4, 3, 5, 6, 7, 8, 9])
  | 14, 1, 4 => some (30, [1, 0, 4, 2, 3, 5, 6, 7, 8, 9], [1, 0, 3, 4, 2, 5, 6, 7, 8, 9])
  | 14, 2, 4 => some (30, [1, 4, 0, 2, 3, 5, 6, 7, 8, 9], [2, 0, 3, 4, 1, 5, 6, 7, 8, 9])
  | 14, 3, 4 => some (30, [4, 1, 2, 0, 3, 5, 6, 7, 8, 9], [3, 1, 2, 4, 0, 5, 6, 7, 8, 9])
  | 14, 4, 5 => some (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 15, 0, 3 => some (23, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9])
  | 15, 0, 4 => some (23, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9], [0, 2, 4, 1, 3, 5, 6, 7, 8, 9])
  | 15, 1, 2 => some (22, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9], [1, 2, 0, 3, 4, 5, 6, 7, 8, 9])
  | 15, 1, 4 => some (30, [1, 0, 4, 3, 2, 5, 6, 7, 8, 9], [1, 0, 4, 3, 2, 5, 6, 7, 8, 9])
  | 15, 2, 3 => some (30, [1, 4, 0, 2, 3, 5, 6, 7, 8, 9], [2, 0, 3, 4, 1, 5, 6, 7, 8, 9])
  | 15, 3, 4 => some (38, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 15, 0, 5 => some (32, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9], [0, 1, 2, 5, 3, 4, 6, 7, 8, 9])
  | 15, 1, 5 => some (33, [1, 0, 4, 2, 5, 3, 6, 7, 8, 9], [1, 0, 3, 5, 2, 4, 6, 7, 8, 9])
  | 15, 2, 5 => some (33, [1, 4, 0, 5, 2, 3, 6, 7, 8, 9], [2, 0, 4, 5, 1, 3, 6, 7, 8, 9])
  | 15, 3, 5 => some (39, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 15, 4, 5 => some (39, [0, 2, 1, 4, 3, 5, 6, 7, 8, 9], [0, 2, 1, 4, 3, 5, 6, 7, 8, 9])
  | 15, 5, 6 => some (40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 16, 0, 3 => some (24, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9])
  | 16, 0, 4 => some (32, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9], [0, 1, 4, 2, 3, 5, 6, 7, 8, 9])
  | 16, 0, 5 => some (32, [0, 1, 3, 4, 5, 2, 6, 7, 8, 9], [0, 1, 5, 2, 3, 4, 6, 7, 8, 9])
  | 16, 1, 2 => some (24, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9], [1, 0, 2, 3, 4, 5, 6, 7, 8, 9])
  | 16, 1, 4 => some (32, [1, 0, 4, 3, 2, 5, 6, 7, 8, 9], [1, 0, 4, 3, 2, 5, 6, 7, 8, 9])
  | 16, 1, 5 => some (32, [1, 0, 4, 3, 5, 2, 6, 7, 8, 9], [1, 0, 5, 3, 2, 4, 6, 7, 8, 9])
  | 16, 2, 3 => some (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 16, 2, 4 => some (39, [0, 2, 1, 4, 3, 5, 6, 7, 8, 9], [0, 2, 1, 4, 3, 5, 6, 7, 8, 9])
  | 16, 2, 5 => some (39, [0, 2, 1, 4, 5, 3, 6, 7, 8, 9], [0, 2, 1, 5, 3, 4, 6, 7, 8, 9])
  | 16, 3, 4 => some (39, [2, 0, 4, 1, 3, 5, 6, 7, 8, 9], [1, 3, 0, 4, 2, 5, 6, 7, 8, 9])
  | 16, 3, 5 => some (39, [2, 0, 4, 1, 5, 3, 6, 7, 8, 9], [1, 3, 0, 5, 2, 4, 6, 7, 8, 9])
  | 16, 0, 6 => some (34, [0, 1, 2, 4, 5, 6, 3, 7, 8, 9], [0, 1, 2, 6, 3, 4, 5, 7, 8, 9])
  | 16, 1, 6 => some (34, [1, 0, 4, 2, 5, 6, 3, 7, 8, 9], [1, 0, 3, 6, 2, 4, 5, 7, 8, 9])
  | 16, 2, 6 => some (40, [0, 1, 2, 3, 5, 6, 4, 7, 8, 9], [0, 1, 2, 3, 6, 4, 5, 7, 8, 9])
  | 16, 3, 6 => some (40, [1, 0, 3, 2, 5, 6, 4, 7, 8, 9], [1, 0, 3, 2, 6, 4, 5, 7, 8, 9])
  | 16, 4, 6 => some (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 16, 5, 6 => some (41, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9])
  | 16, 6, 7 => some (42, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 17, 0, 3 => some (31, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 3, 1, 2, 4, 5, 6, 7, 8, 9])
  | 17, 0, 4 => some (33, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9], [0, 4, 1, 2, 3, 5, 6, 7, 8, 9])
  | 17, 0, 5 => some (33, [0, 2, 3, 4, 5, 1, 6, 7, 8, 9], [0, 5, 1, 2, 3, 4, 6, 7, 8, 9])
  | 17, 1, 2 => some (25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 17, 1, 3 => some (33, [4, 1, 5, 0, 2, 3, 6, 7, 8, 9], [3, 1, 4, 5, 0, 2, 6, 7, 8, 9])
  | 17, 1, 4 => some (39, [2, 0, 4, 3, 1, 5, 6, 7, 8, 9], [1, 4, 0, 3, 2, 5, 6, 7, 8, 9])
  | 17, 1, 5 => some (39, [2, 0, 4, 3, 5, 1, 6, 7, 8, 9], [1, 5, 0, 3, 2, 4, 6, 7, 8, 9])
  | 17, 2, 3 => some (33, [4, 5, 1, 0, 2, 3, 6, 7, 8, 9], [3, 2, 4, 5, 0, 1, 6, 7, 8, 9])
  | 17, 2, 4 => some (39, [2, 4, 0, 3, 1, 5, 6, 7, 8, 9], [2, 4, 0, 3, 1, 5, 6, 7, 8, 9])
  | 17, 2, 5 => some (39, [2, 4, 0, 3, 5, 1, 6, 7, 8, 9], [2, 5, 0, 3, 1, 4, 6, 7, 8, 9])
  | 17, 4, 5 => some (25, [3, 4, 5, 0, 1, 2, 6, 7, 8, 9], [3, 4, 5, 0, 1, 2, 6, 7, 8, 9])
  | 17, 0, 6 => some (35, [0, 1, 2, 4, 5, 6, 3, 7, 8, 9], [0, 1, 2, 6, 3, 4, 5, 7, 8, 9])
  | 17, 1, 6 => some (41, [0, 1, 2, 4, 5, 6, 3, 7, 8, 9], [0, 1, 2, 6, 3, 4, 5, 7, 8, 9])
  | 17, 2, 6 => some (41, [0, 2, 1, 4, 5, 6, 3, 7, 8, 9], [0, 2, 1, 6, 3, 4, 5, 7, 8, 9])
  | 17, 3, 6 => some (35, [4, 5, 6, 0, 1, 2, 3, 7, 8, 9], [3, 4, 5, 6, 0, 1, 2, 7, 8, 9])
  | 17, 4, 6 => some (41, [4, 5, 6, 0, 1, 2, 3, 7, 8, 9], [3, 4, 5, 6, 0, 1, 2, 7, 8, 9])
  | 17, 5, 6 => some (41, [4, 5, 6, 0, 2, 1, 3, 7, 8, 9], [3, 5, 4, 6, 0, 1, 2, 7, 8, 9])
  | 17, 6, 7 => some (43, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 18, 0, 3 => some (34, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 3, 1, 2, 4, 5, 6, 7, 8, 9])
  | 18, 0, 4 => some (34, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9], [0, 4, 1, 2, 3, 5, 6, 7, 8, 9])
  | 18, 0, 5 => some (34, [0, 2, 3, 5, 6, 1, 4, 7, 8, 9], [0, 5, 1, 2, 6, 3, 4, 7, 8, 9])
  | 18, 0, 6 => some (34, [0, 2, 3, 5, 6, 4, 1, 7, 8, 9], [0, 6, 1, 2, 5, 3, 4, 7, 8, 9])
  | 18, 1, 2 => some (26, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 18, 1, 3 => some (40, [1, 0, 3, 2, 4, 5, 6, 7, 8, 9], [1, 0, 3, 2, 4, 5, 6, 7, 8, 9])
  | 18, 1, 4 => some (40, [1, 0, 3, 4, 2, 5, 6, 7, 8, 9], [1, 0, 4, 2, 3, 5, 6, 7, 8, 9])
  | 18, 1, 5 => some (40, [1, 0, 3, 5, 6, 2, 4, 7, 8, 9], [1, 0, 5, 2, 6, 3, 4, 7, 8, 9])
  | 18, 1, 6 => some (40, [1, 0, 3, 5, 6, 4, 2, 7, 8, 9], [1, 0, 6, 2, 5, 3, 4, 7, 8, 9])
  | 18, 2, 3 => some (40, [1, 3, 0, 2, 4, 5, 6, 7, 8, 9], [2, 0, 3, 1, 4, 5, 6, 7, 8, 9])
  | 18, 2, 4 => some (40, [1, 3, 0, 4, 2, 5, 6, 7, 8, 9], [2, 0, 4, 1, 3, 5, 6, 7, 8, 9])
  | 18, 2, 5 => some (40, [1, 3, 0, 5, 6, 2, 4, 7, 8, 9], [2, 0, 5, 1, 6, 3, 4, 7, 8, 9])
  | 18, 2, 6 => some (40, [1, 3, 0, 5, 6, 4, 2, 7, 8, 9], [2, 0, 6, 1, 5, 3, 4, 7, 8, 9])
  | 18, 3, 5 => some (41, [4, 5, 6, 0, 2, 1, 3, 7, 8, 9], [3, 5, 4, 6, 0, 1, 2, 7, 8, 9])
  | 18, 3, 6 => some (41, [4, 5, 6, 0, 2, 3, 1, 7, 8, 9], [3, 6, 4, 5, 0, 1, 2, 7, 8, 9])
  | 18, 4, 5 => some (41, [4, 5, 6, 2, 0, 1, 3, 7, 8, 9], [4, 5, 3, 6, 0, 1, 2, 7, 8, 9])
  | 18, 4, 6 => some (41, [4, 5, 6, 2, 0, 3, 1, 7, 8, 9], [4, 6, 3, 5, 0, 1, 2, 7, 8, 9])
  | 18, 0, 7 => some (36, [0, 1, 2, 4, 5, 6, 7, 3, 8, 9], [0, 1, 2, 7, 3, 4, 5, 6, 8, 9])
  | 18, 1, 7 => some (42, [0, 1, 2, 4, 5, 6, 7, 3, 8, 9], [0, 1, 2, 7, 3, 4, 5, 6, 8, 9])
  | 18, 2, 7 => some (42, [0, 2, 1, 4, 5, 6, 7, 3, 8, 9], [0, 2, 1, 7, 3, 4, 5, 6, 8, 9])
  | 18, 3, 7 => some (43, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9], [0, 1, 2, 3, 4, 7, 5, 6, 8, 9])
  | 18, 4, 7 => some (43, [0, 1, 2, 4, 3, 6, 7, 5, 8, 9], [0, 1, 2, 4, 3, 7, 5, 6, 8, 9])
  | 18, 5, 7 => some (43, [0, 1, 2, 6, 7, 3, 4, 5, 8, 9], [0, 1, 2, 5, 6, 7, 3, 4, 8, 9])
  | 18, 6, 7 => some (43, [0, 1, 2, 6, 7, 4, 3, 5, 8, 9], [0, 1, 2, 6, 5, 7, 3, 4, 8, 9])
  | 18, 7, 8 => some (44, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | 19, 0, 2 => some (42, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9])
  | 19, 0, 3 => some (42, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], [0, 3, 1, 2, 4, 5, 6, 7, 8, 9])
  | 19, 0, 4 => some (42, [0, 2, 4, 5, 1, 3, 6, 7, 8, 9], [0, 4, 1, 5, 2, 3, 6, 7, 8, 9])
  | 19, 0, 5 => some (42, [0, 2, 4, 5, 3, 1, 6, 7, 8, 9], [0, 5, 1, 4, 2, 3, 6, 7, 8, 9])
  | 19, 0, 6 => some (42, [0, 2, 4, 5, 6, 7, 1, 3, 8, 9], [0, 6, 1, 7, 2, 3, 4, 5, 8, 9])
  | 19, 0, 7 => some (42, [0, 2, 4, 5, 6, 7, 3, 1, 8, 9], [0, 7, 1, 6, 2, 3, 4, 5, 8, 9])
  | 19, 1, 2 => some (42, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9], [1, 2, 0, 3, 4, 5, 6, 7, 8, 9])
  | 19, 1, 3 => some (42, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9], [1, 3, 0, 2, 4, 5, 6, 7, 8, 9])
  | 19, 1, 4 => some (42, [2, 0, 4, 5, 1, 3, 6, 7, 8, 9], [1, 4, 0, 5, 2, 3, 6, 7, 8, 9])
  | 19, 1, 5 => some (42, [2, 0, 4, 5, 3, 1, 6, 7, 8, 9], [1, 5, 0, 4, 2, 3, 6, 7, 8, 9])
  | 19, 1, 6 => some (42, [2, 0, 4, 5, 6, 7, 1, 3, 8, 9], [1, 6, 0, 7, 2, 3, 4, 5, 8, 9])
  | 19, 1, 7 => some (42, [2, 0, 4, 5, 6, 7, 3, 1, 8, 9], [1, 7, 0, 6, 2, 3, 4, 5, 8, 9])
  | 19, 2, 4 => some (42, [4, 5, 0, 2, 1, 3, 6, 7, 8, 9], [2, 4, 3, 5, 0, 1, 6, 7, 8, 9])
  | 19, 2, 5 => some (42, [4, 5, 0, 2, 3, 1, 6, 7, 8, 9], [2, 5, 3, 4, 0, 1, 6, 7, 8, 9])
  | 19, 2, 6 => some (42, [4, 5, 0, 2, 6, 7, 1, 3, 8, 9], [2, 6, 3, 7, 0, 1, 4, 5, 8, 9])
  | 19, 2, 7 => some (42, [4, 5, 0, 2, 6, 7, 3, 1, 8, 9], [2, 7, 3, 6, 0, 1, 4, 5, 8, 9])
  | 19, 3, 4 => some (42, [4, 5, 2, 0, 1, 3, 6, 7, 8, 9], [3, 4, 2, 5, 0, 1, 6, 7, 8, 9])
  | 19, 3, 5 => some (42, [4, 5, 2, 0, 3, 1, 6, 7, 8, 9], [3, 5, 2, 4, 0, 1, 6, 7, 8, 9])
  | 19, 3, 6 => some (42, [4, 5, 2, 0, 6, 7, 1, 3, 8, 9], [3, 6, 2, 7, 0, 1, 4, 5, 8, 9])
  | 19, 3, 7 => some (42, [4, 5, 2, 0, 6, 7, 3, 1, 8, 9], [3, 7, 2, 6, 0, 1, 4, 5, 8, 9])
  | 19, 4, 6 => some (42, [4, 5, 6, 7, 0, 2, 1, 3, 8, 9], [4, 6, 5, 7, 0, 1, 2, 3, 8, 9])
  | 19, 4, 7 => some (42, [4, 5, 6, 7, 0, 2, 3, 1, 8, 9], [4, 7, 5, 6, 0, 1, 2, 3, 8, 9])
  | 19, 5, 6 => some (42, [4, 5, 6, 7, 2, 0, 1, 3, 8, 9], [5, 6, 4, 7, 0, 1, 2, 3, 8, 9])
  | 19, 5, 7 => some (42, [4, 5, 6, 7, 2, 0, 3, 1, 8, 9], [5, 7, 4, 6, 0, 1, 2, 3, 8, 9])
  | 19, 0, 8 => some (44, [0, 1, 3, 4, 5, 6, 7, 8, 2, 9], [0, 1, 8, 2, 3, 4, 5, 6, 7, 9])
  | 19, 1, 8 => some (44, [1, 0, 3, 4, 5, 6, 7, 8, 2, 9], [1, 0, 8, 2, 3, 4, 5, 6, 7, 9])
  | 19, 2, 8 => some (44, [3, 4, 0, 1, 5, 6, 7, 8, 2, 9], [2, 3, 8, 0, 1, 4, 5, 6, 7, 9])
  | 19, 3, 8 => some (44, [3, 4, 1, 0, 5, 6, 7, 8, 2, 9], [3, 2, 8, 0, 1, 4, 5, 6, 7, 9])
  | 19, 4, 8 => some (44, [3, 4, 5, 6, 0, 1, 7, 8, 2, 9], [4, 5, 8, 0, 1, 2, 3, 6, 7, 9])
  | 19, 5, 8 => some (44, [3, 4, 5, 6, 1, 0, 7, 8, 2, 9], [5, 4, 8, 0, 1, 2, 3, 6, 7, 9])
  | 19, 6, 8 => some (44, [3, 4, 5, 6, 7, 8, 0, 1, 2, 9], [6, 7, 8, 0, 1, 2, 3, 4, 5, 9])
  | 19, 7, 8 => some (44, [3, 4, 5, 6, 7, 8, 1, 0, 2, 9], [7, 6, 8, 0, 1, 2, 3, 4, 5, 9])
  | 19, 8, 9 => some (45, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  | _, _, _ => none

private def checkOneTrans (idx : Fin 20) (a b : Fin 10) : Bool :=
  let idx46 : Fin 46 := ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩
  let m := canonActive idx46
  if !(a.val < b.val && ((b.val < m) || (a.val < m && b.val == m) || (a.val == m && b.val == m + 1))) then true
  else if canonAdj idx46 a b then true
  else match transLookup idx.val a.val b.val with
  | none => false
  | some (tgt, p, inv) =>
    if h : tgt < 46 then
      let tgt46 : Fin 46 := ⟨tgt, h⟩
      let es1 := (a, b) :: canonEdges idx46
      let es2 := canonEdges tgt46
      (List.finRange 10).all (fun x => applyPerm inv (applyPerm p x) == x && applyPerm p (applyPerm inv x) == x) &&
      es1.all (fun e => edgeListAdj es2 (applyPerm p e.1) (applyPerm p e.2)) &&
      es2.all (fun e => edgeListAdj es1 (applyPerm inv e.1) (applyPerm inv e.2))
    else false

private theorem checkAllTrans_ok : ∀ (idx : Fin 20) (a b : Fin 10), checkOneTrans idx a b = true := by decide

private def canonBoundsOk (idx : Fin 46) : Bool :=
  (canonEdges idx).all fun e => e.1.val < e.2.val && e.2.val < canonActive idx

private theorem canonBounds_ok : ∀ idx : Fin 46, canonBoundsOk idx = true := by decide
private theorem canonActive_le_8 : ∀ idx : Fin 20, canonActive ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩ ≤ 8 := by decide
private theorem canonAdj_symm : ∀ (idx : Fin 46) (u v : Fin 10), canonAdj idx u v = canonAdj idx v u := by decide
private theorem canonAdj_irrefl : ∀ (idx : Fin 46) (u : Fin 10), canonAdj idx u u = false := by decide
private theorem canonEdgeCount_lt5 : ∀ idx : Fin 46, (canonInv idx).e < 5 → idx.val < 20 := by decide

private def deg10 (idx : Fin 46) (v : Fin 10) : Int :=
  Int.ofNat ((List.finRange 10).filter (fun w => canonAdj idx v w)).length

private def listSumInt (l : List Int) : Int := l.foldl (· + ·) 0

private def compInvRaw (idx : Fin 46) : GraphInv :=
  let verts := List.finRange 10
  let sumD := listSumInt (verts.map (fun v => deg10 idx v))
  let s2 := listSumInt (verts.map (fun v => deg10 idx v * deg10 idx v))
  let s3 := listSumInt (verts.map (fun v => deg10 idx v * deg10 idx v * deg10 idx v))
  let s4 := listSumInt (verts.map (fun v => deg10 idx v * deg10 idx v * deg10 idx v * deg10 idx v))
  let m2x2 := listSumInt (verts.map (fun u => listSumInt (verts.map (fun v => if canonAdj idx u v then deg10 idx u * deg10 idx v else 0))))
  let k3x6 := listSumInt (verts.map (fun u => listSumInt (verts.map (fun v => if canonAdj idx u v then listSumInt (verts.map (fun w => if canonAdj idx v w && canonAdj idx w u then (1 : Int) else 0)) else 0))))
  let t1x6 := listSumInt (verts.map (fun u => listSumInt (verts.map (fun v => if canonAdj idx u v then listSumInt (verts.map (fun w => if canonAdj idx v w && canonAdj idx w u then deg10 idx u + deg10 idx v + deg10 idx w else 0)) else 0))))
  let c4x8 := listSumInt (verts.map (fun u => listSumInt (verts.map (fun v => if u != v then let cn := Int.ofNat ((verts.filter (fun w => canonAdj idx u w && canonAdj idx v w)).length); cn * (cn - 1) else 0))))
  ⟨sumD, s2, s3, k3x6, s4, m2x2, t1x6, c4x8⟩

private theorem compInvRaw_eq : ∀ idx : Fin 46, compInvRaw idx = let c := canonInv idx; ⟨2 * c.e, c.s2, c.s3, 6 * c.k3, c.s4, 2 * c.m2, 6 * c.t1, 8 * c.c4⟩ := by decide

private def sepPair (i1 i2 : Fin 46) : Bool :=
  if i1 == i2 then true else
  let a := canonInv i1; let b := canonInv i2
  let dE := b.e - a.e; let dS2 := b.s2 - a.s2; let dS3 := b.s3 - a.s3; let dK3 := b.k3 - a.k3
  let dS4 := b.s4 - a.s4; let dM2 := b.m2 - a.m2; let dT1 := b.t1 - a.t1; let dC4 := b.c4 - a.c4
  if dE != 0 then true
  else if dS2 != 0 then true
  else if dK3 == 0 && dS3 != 0 then true
  else if dK3 > 0 && !(6 * dK3 <= 8 * dS3 && dS3 <= 6 * dK3) then true
  else if dK3 < 0 && !(6 * dK3 <= dS3 && 8 * dS3 <= 6 * dK3) then true
  else if dS3 == 0 && dK3 == 0 && dS4 == 0 && dT1 == 0 && dC4 == 0 && dM2 != 0 then true
  else if dS3 == 0 && dK3 == 0 && dS4 == 0 && dT1 == 0 && dC4 == dM2 && dM2 != 0 then true
  else if (dS3 == -6 && dK3 == -1 && dS4 == -36 && dM2 == 0 && dT1 == -7 && dC4 == 0) then true
  else if (dS3 == 6 && dK3 == 1 && dS4 == 36 && dM2 == 0 && dT1 == 7 && dC4 == 0) then true
  else false

private theorem sepPair_ok : ∀ i1 i2 : Fin 46, sepPair i1 i2 = true := by decide

-- Active vertices: vertices with positive degree (equivalently, incident to at least one edge)
private noncomputable def activeVerts {n : ℕ} (F : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter (fun v => 0 < F.degree v)

private lemma mem_activeVerts_of_adj {n : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}
    (h : F.Adj u v) : u ∈ activeVerts F := by
  simp only [activeVerts, Finset.mem_filter, mem_univ, true_and]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset F u v).mpr h⟩

private lemma not_adj_of_not_mem_activeVerts {n : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}
    (hu : u ∉ activeVerts F) : ¬ F.Adj u v :=
  fun h => hu (mem_activeVerts_of_adj h)

private lemma gDeg_eq_zero_of_not_mem_activeVerts {n : ℕ} {F : SimpleGraph (Fin n)} {v : Fin n}
    (hv : v ∉ activeVerts F) : gDeg F v = 0 := by
  simp only [activeVerts, Finset.mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hv
  unfold gDeg; exact_mod_cast hv

private lemma activeVerts_card_le {n : ℕ} (F : SimpleGraph (Fin n)) :
    (activeVerts F).card ≤ 2 * F.edgeFinset.card := by
  have h1 : (activeVerts F).card ≤ ∑ v ∈ activeVerts F, F.degree v := by
    calc (activeVerts F).card = ∑ _v ∈ activeVerts F, 1 := by simp
      _ ≤ ∑ v ∈ activeVerts F, F.degree v := by
          apply Finset.sum_le_sum
          intro v hv
          simp only [activeVerts, Finset.mem_filter, mem_univ, true_and] at hv
          exact hv
  have h2 : ∑ v ∈ activeVerts F, F.degree v ≤ ∑ v : Fin n, F.degree v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : ∑ v : Fin n, F.degree v = 2 * F.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges F
  omega

-- An ActiveIso is a bijection between activeVerts preserving adjacency!
private structure ActiveIso {n m : ℕ} (F : SimpleGraph (Fin n)) (G : SimpleGraph (Fin m)) where
  toEquiv : {v : Fin n // v ∈ activeVerts F} ≃ {w : Fin m // w ∈ activeVerts G}
  map_rel_iff' : ∀ a b, G.Adj (toEquiv a).1 (toEquiv b).1 ↔ F.Adj a.1 b.1

private noncomputable def ActiveIso.symm {n m : ℕ} {F : SimpleGraph (Fin n)} {G : SimpleGraph (Fin m)}
    (φ : ActiveIso F G) : ActiveIso G F where
  toEquiv := φ.toEquiv.symm
  map_rel_iff' a b := by
    have := φ.map_rel_iff' (φ.toEquiv.symm a) (φ.toEquiv.symm b)
    simpa using this.symm

private noncomputable def ActiveIso.trans {n m k : ℕ} {F : SimpleGraph (Fin n)}
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin k)}
    (φ : ActiveIso F G) (ψ : ActiveIso G H) : ActiveIso F H where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_rel_iff' a b := (ψ.map_rel_iff' (φ.toEquiv a) (φ.toEquiv b)).trans (φ.map_rel_iff' a b)

private noncomputable def ActiveIso.ofIso {n m : ℕ} {F : SimpleGraph (Fin n)} {G : SimpleGraph (Fin m)}
    (e : F ≃g G) : ActiveIso F G where
  toEquiv :=
    { toFun := fun ⟨v, hv⟩ => ⟨e v, by
        simp only [activeVerts, Finset.mem_filter, mem_univ, true_and] at hv ⊢
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv ⊢
        rcases Finset.card_pos.mp hv with ⟨w, hw⟩
        exact Finset.card_pos.mpr ⟨e w, (SimpleGraph.mem_neighborFinset G _ _).mpr
          (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset F _ _).mp hw))⟩⟩
      invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
        simp only [activeVerts, Finset.mem_filter, mem_univ, true_and] at hw ⊢
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hw ⊢
        rcases Finset.card_pos.mp hw with ⟨u, hu⟩
        exact Finset.card_pos.mpr ⟨e.symm u, (SimpleGraph.mem_neighborFinset F _ _).mpr
          (e.symm.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hu))⟩⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) }
  map_rel_iff' a b := e.map_rel_iff

-- Extend ActiveIso on the same Fin n to a full SimpleGraph.Iso!
private lemma activeIso_to_iso {n : ℕ} {F G : SimpleGraph (Fin n)} (φ : ActiveIso F G) :
    Nonempty (F ≃g G) := by
  have hcard_act : (activeVerts F).card = (activeVerts G).card := by
    have := Fintype.card_congr φ.toEquiv
    simpa using this
  have hcard_compl : (activeVerts F)ᶜ.card = (activeVerts G)ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard_act]
  have e_compl : {v : Fin n // v ∉ activeVerts F} ≃ {w : Fin n // w ∉ activeVerts G} := by
    apply Fintype.equivOfCardEq
    have h1 : Fintype.card {v : Fin n // v ∉ activeVerts F} = (activeVerts F)ᶜ.card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact { toFun := fun ⟨v, hv⟩ => ⟨v, Finset.mem_compl.mpr hv⟩
              invFun := fun ⟨v, hv⟩ => ⟨v, Finset.mem_compl.mp hv⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
    have h2 : Fintype.card {w : Fin n // w ∉ activeVerts G} = (activeVerts G)ᶜ.card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact { toFun := fun ⟨w, hw⟩ => ⟨w, Finset.mem_compl.mpr hw⟩
              invFun := fun ⟨w, hw⟩ => ⟨w, Finset.mem_compl.mp hw⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
    omega
  let toFun : Fin n → Fin n := fun v =>
    if hv : v ∈ activeVerts F then (φ.toEquiv ⟨v, hv⟩).1 else (e_compl ⟨v, hv⟩).1
  let invFun : Fin n → Fin n := fun w =>
    if hw : w ∈ activeVerts G then (φ.toEquiv.symm ⟨w, hw⟩).1 else (e_compl.symm ⟨w, hw⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    dsimp only [toFun, invFun]
    by_cases hv : v ∈ activeVerts F
    · simp only [hv, ↓reduceDIte, (φ.toEquiv ⟨v, hv⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [hv, ↓reduceDIte, (e_compl ⟨v, hv⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro w
    dsimp only [toFun, invFun]
    by_cases hw : w ∈ activeVerts G
    · simp only [hw, ↓reduceDIte, (φ.toEquiv.symm ⟨w, hw⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [hw, ↓reduceDIte, (e_compl.symm ⟨w, hw⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright, map_rel_iff' := ?_ }⟩
  intro a b
  change G.Adj (toFun a) (toFun b) ↔ F.Adj a b
  dsimp only [toFun]
  by_cases ha : a ∈ activeVerts F <;> by_cases hb : b ∈ activeVerts F
  · simp only [ha, hb, ↓reduceDIte]
    exact φ.map_rel_iff' ⟨a, ha⟩ ⟨b, hb⟩
  · simp only [ha, hb, ↓reduceDIte]
    have h1 : ¬ G.Adj (φ.toEquiv ⟨a, ha⟩).1 (e_compl ⟨b, hb⟩).1 := fun h =>
      (e_compl ⟨b, hb⟩).2 (mem_activeVerts_of_adj h.symm)
    have h2 : ¬ F.Adj a b := fun h => hb (mem_activeVerts_of_adj h.symm)
    simp [h1, h2]
  · simp only [ha, hb, ↓reduceDIte]
    have h1 : ¬ G.Adj (e_compl ⟨a, ha⟩).1 (φ.toEquiv ⟨b, hb⟩).1 := fun h =>
      (e_compl ⟨a, ha⟩).2 (mem_activeVerts_of_adj h)
    have h2 : ¬ F.Adj a b := fun h => ha (mem_activeVerts_of_adj h)
    simp [h1, h2]
  · simp only [ha, hb, ↓reduceDIte]
    have h1 : ¬ G.Adj (e_compl ⟨a, ha⟩).1 (e_compl ⟨b, hb⟩).1 := fun h =>
      (e_compl ⟨a, ha⟩).2 (mem_activeVerts_of_adj h)
    have h2 : ¬ F.Adj a b := fun h => ha (mem_activeVerts_of_adj h)
    simp [h1, h2]

-- ActiveIso preserves gDeg on active vertices and all 8 graph invariants!
private lemma ActiveIso.gDeg_eq {n m : ℕ} {F : SimpleGraph (Fin n)} {G : SimpleGraph (Fin m)}
    (φ : ActiveIso F G) (a : {v : Fin n // v ∈ activeVerts F}) :
    gDeg G (φ.toEquiv a).1 = gDeg F a.1 := by
  unfold gDeg
  have h1 : (G.neighborFinset (φ.toEquiv a).1).card = (F.neighborFinset a.1).card := by
    apply Finset.card_bij (fun w hw => (φ.toEquiv.symm ⟨w, mem_activeVerts_of_adj
      ((SimpleGraph.mem_neighborFinset G _ _).mp hw).symm⟩).1)
    · intro w hw
      have hadj : G.Adj (φ.toEquiv a).1 w := (SimpleGraph.mem_neighborFinset G _ _).mp hw
      have hw' : w ∈ activeVerts G := mem_activeVerts_of_adj hadj.symm
      rw [SimpleGraph.mem_neighborFinset]
      have := (φ.map_rel_iff' a (φ.toEquiv.symm ⟨w, hw'⟩)).mp (by simpa using hadj)
      exact this
    · intro w1 hw1 w2 hw2 heq
      have hsub : φ.toEquiv.symm ⟨w1, mem_activeVerts_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hw1).symm⟩ =
          φ.toEquiv.symm ⟨w2, mem_activeVerts_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hw2).symm⟩ :=
        Subtype.ext heq
      exact congrArg Subtype.val (φ.toEquiv.symm.injective hsub)
    · intro u hu
      have hadj : F.Adj a.1 u := (SimpleGraph.mem_neighborFinset F _ _).mp hu
      have hu' : u ∈ activeVerts F := mem_activeVerts_of_adj hadj.symm
      refine ⟨(φ.toEquiv ⟨u, hu'⟩).1, (SimpleGraph.mem_neighborFinset G _ _).mpr
        ((φ.map_rel_iff' a ⟨u, hu'⟩).mpr hadj), ?_⟩
      simp
  have ha : G.degree (φ.toEquiv a).1 = (G.neighborFinset (φ.toEquiv a).1).card := by
    convert (SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := (φ.toEquiv a).1)).symm
  have hb : F.degree a.1 = (F.neighborFinset a.1).card := by
    convert (SimpleGraph.card_neighborFinset_eq_degree (G := F) (v := a.1)).symm
  omega

private lemma ActiveIso.gP_eq {n m : ℕ} {F : SimpleGraph (Fin n)} {G : SimpleGraph (Fin m)}
    (φ : ActiveIso F G) {r : ℕ} (hr : 1 ≤ r) :
    gP F r = gP G r := by
  unfold gP
  have hF : (∑ v : Fin n, gDeg F v ^ r) = ∑ a : {v : Fin n // v ∈ activeVerts F}, gDeg F a.1 ^ r := by
    rw [← Finset.sum_subset (Finset.subset_univ (activeVerts F))]
    · exact (Finset.sum_attach (activeVerts F) (fun v => gDeg F v ^ r)).symm
    · intro v _ hv; rw [gDeg_eq_zero_of_not_mem_activeVerts hv, zero_pow (by omega)]
  have hG : (∑ w : Fin m, gDeg G w ^ r) = ∑ b : {w : Fin m // w ∈ activeVerts G}, gDeg G b.1 ^ r := by
    rw [← Finset.sum_subset (Finset.subset_univ (activeVerts G))]
    · exact (Finset.sum_attach (activeVerts G) (fun w => gDeg G w ^ r)).symm
    · intro w _ hw; rw [gDeg_eq_zero_of_not_mem_activeVerts hw, zero_pow (by omega)]
  rw [hF, hG]
  exact Fintype.sum_equiv φ.toEquiv _ _ (fun a => by rw [φ.gDeg_eq a])

private lemma ActiveIso.gM2_eq {n m : ℕ} {F : SimpleGraph (Fin n)} {G : SimpleGraph (Fin m)}
    (φ : ActiveIso F G) : gM2 F = gM2 G := by
  unfold gM2
  have hF : (∑ u : Fin n, ∑ v : Fin n, if F.Adj u v then gDeg F u * gDeg F v else 0) =
      ∑ a : {v : Fin n // v ∈ activeVerts F}, ∑ b : {v : Fin n // v ∈ activeVerts F},
        if F.Adj a.1 b.1 then gDeg F a.1 * gDeg F b.1 else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (activeVerts F))]
    · rw [← Finset.sum_attach (activeVerts F)]
      congr 1; ext a
      rw [← Finset.sum_subset (Finset.subset_univ (activeVerts F))]
      · exact (Finset.sum_attach (activeVerts F) _).symm
      · intro v _ hv
        have hna : ¬ F.Adj a.1 v := fun h => hv (mem_activeVerts_of_adj h.symm)
        simp [hna]
    · intro u _ hu; apply Finset.sum_eq_zero; intro v _; simp [not_adj_of_not_mem_activeVerts hu]
  have hG : (∑ u : Fin m, ∑ v : Fin m, if G.Adj u v then gDeg G u * gDeg G v else 0) =
      ∑ a : {w : Fin m // w ∈ activeVerts G}, ∑ b : {w : Fin m // w ∈ activeVerts G},
        if G.Adj a.1 b.1 then gDeg G a.1 * gDeg G b.1 else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (activeVerts G))]
    · rw [← Finset.sum_attach (activeVerts G)]
      congr 1; ext a
      rw [← Finset.sum_subset (Finset.subset_univ (activeVerts G))]
      · exact (Finset.sum_attach (activeVerts G) _).symm
      · intro v _ hv
        have hna : ¬ G.Adj a.1 v := fun h => hv (mem_activeVerts_of_adj h.symm)
        simp [hna]
    · intro u _ hu; apply Finset.sum_eq_zero; intro v _; simp [not_adj_of_not_mem_activeVerts hu]
  rw [hF, hG]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun a => ?_
  refine Fintype.sum_equiv φ.toEquiv _ _ fun b => ?_
  simp only [φ.map_rel_iff', φ.gDeg_eq]

private lemma ActiveIso.gK3_eq {n m : ℕ} {F : SimpleGraph (Fin n)} {G : SimpleGraph (Fin m)}
    (φ : ActiveIso F G) : gK3 F = gK3 G := by
  unfold gK3
  have hred : ∀ {k : ℕ} (H : SimpleGraph (Fin k)),
      (∑ u : Fin k, ∑ v : Fin k, ∑ w : Fin k, if H.Adj u v ∧ H.Adj v w ∧ H.Adj w u then (1 : ℤ) else 0) =
      ∑ a : {x : Fin k // x ∈ activeVerts H}, ∑ b : {x : Fin k // x ∈ activeVerts H},
        ∑ c : {x : Fin k // x ∈ activeVerts H},
          if H.Adj a.1 b.1 ∧ H.Adj b.1 c.1 ∧ H.Adj c.1 a.1 then (1 : ℤ) else 0 := by
    intro k H
    rw [← Finset.sum_subset (Finset.subset_univ (activeVerts H))]
    · rw [← Finset.sum_attach (activeVerts H)]; congr 1; ext a
      rw [← Finset.sum_subset (Finset.subset_univ (activeVerts H))]
      · rw [← Finset.sum_attach (activeVerts H)]; congr 1; ext b
        rw [← Finset.sum_subset (Finset.subset_univ (activeVerts H))]
        · exact (Finset.sum_attach (activeVerts H) _).symm
        · intro w _ hw; simp [not_adj_of_not_mem_activeVerts hw]
      · intro v _ hv; apply Finset.sum_eq_zero; intro w _; simp [not_adj_of_not_mem_activeVerts hv]
    · intro u _ hu; apply Finset.sum_eq_zero; intro v _; apply Finset.sum_eq_zero; intro w _
      simp [not_adj_of_not_mem_activeVerts hu]
  rw [hred F, hred G]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun a => ?_
  refine Fintype.sum_equiv φ.toEquiv _ _ fun b => ?_
  refine Fintype.sum_equiv φ.toEquiv _ _ fun c => ?_
  simp only [φ.map_rel_iff']

private lemma ActiveIso.gT1_eq {n m : ℕ} {F : SimpleGraph (Fin n)} {G : SimpleGraph (Fin m)}
    (φ : ActiveIso F G) : gT1 F = gT1 G := by
  unfold gT1
  have hred : ∀ {k : ℕ} (H : SimpleGraph (Fin k)),
      (∑ u : Fin k, ∑ v : Fin k, ∑ w : Fin k,
        if H.Adj u v ∧ H.Adj v w ∧ H.Adj w u then gDeg H u + gDeg H v + gDeg H w else 0) =
      ∑ a : {x : Fin k // x ∈ activeVerts H}, ∑ b : {x : Fin k // x ∈ activeVerts H},
        ∑ c : {x : Fin k // x ∈ activeVerts H},
          if H.Adj a.1 b.1 ∧ H.Adj b.1 c.1 ∧ H.Adj c.1 a.1 then gDeg H a.1 + gDeg H b.1 + gDeg H c.1 else 0 := by
    intro k H
    rw [← Finset.sum_subset (Finset.subset_univ (activeVerts H))]
    · rw [← Finset.sum_attach (activeVerts H)]; congr 1; ext a
      rw [← Finset.sum_subset (Finset.subset_univ (activeVerts H))]
      · rw [← Finset.sum_attach (activeVerts H)]; congr 1; ext b
        rw [← Finset.sum_subset (Finset.subset_univ (activeVerts H))]
        · exact (Finset.sum_attach (activeVerts H) _).symm
        · intro w _ hw; simp [not_adj_of_not_mem_activeVerts hw]
      · intro v _ hv; apply Finset.sum_eq_zero; intro w _; simp [not_adj_of_not_mem_activeVerts hv]
    · intro u _ hu; apply Finset.sum_eq_zero; intro v _; apply Finset.sum_eq_zero; intro w _
      simp [not_adj_of_not_mem_activeVerts hu]
  rw [hred F, hred G]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun a => ?_
  refine Fintype.sum_equiv φ.toEquiv _ _ fun b => ?_
  refine Fintype.sum_equiv φ.toEquiv _ _ fun c => ?_
  simp only [φ.map_rel_iff', φ.gDeg_eq]

private lemma ActiveIso.gC4_eq {n m : ℕ} {F : SimpleGraph (Fin n)} {G : SimpleGraph (Fin m)}
    (φ : ActiveIso F G) : gC4 F = gC4 G := by
  have hcn_zero_l : ∀ {k : ℕ} (H : SimpleGraph (Fin k)) {u v : Fin k},
      u ∉ activeVerts H → gCN H u v = 0 := by
    intro k H u v hu; unfold gCN; apply Finset.sum_eq_zero; intro w _
    simp [not_adj_of_not_mem_activeVerts hu]
  have hcn_zero_r : ∀ {k : ℕ} (H : SimpleGraph (Fin k)) {u v : Fin k},
      v ∉ activeVerts H → gCN H u v = 0 := by
    intro k H u v hv; unfold gCN; apply Finset.sum_eq_zero; intro w _
    simp [not_adj_of_not_mem_activeVerts hv]
  have hcn_eq : ∀ a b : {v : Fin n // v ∈ activeVerts F},
      gCN F a.1 b.1 = gCN G (φ.toEquiv a).1 (φ.toEquiv b).1 := by
    intro a b
    unfold gCN
    have hF : (∑ w : Fin n, if F.Adj a.1 w ∧ F.Adj b.1 w then (1 : ℤ) else 0) =
        ∑ c : {v : Fin n // v ∈ activeVerts F}, if F.Adj a.1 c.1 ∧ F.Adj b.1 c.1 then (1 : ℤ) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (activeVerts F))]
      · exact (Finset.sum_attach (activeVerts F) _).symm
      · intro w _ hw
        have hna : ¬ F.Adj a.1 w := fun h => hw (mem_activeVerts_of_adj h.symm)
        simp [hna]
    have hG : (∑ w : Fin m, if G.Adj (φ.toEquiv a).1 w ∧ G.Adj (φ.toEquiv b).1 w then (1 : ℤ) else 0) =
        ∑ c : {w : Fin m // w ∈ activeVerts G},
          if G.Adj (φ.toEquiv a).1 c.1 ∧ G.Adj (φ.toEquiv b).1 c.1 then (1 : ℤ) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (activeVerts G))]
      · exact (Finset.sum_attach (activeVerts G) _).symm
      · intro w _ hw
        have hna : ¬ G.Adj (φ.toEquiv a).1 w := fun h => hw (mem_activeVerts_of_adj h.symm)
        simp [hna]
    rw [hF, hG]
    refine Fintype.sum_equiv φ.toEquiv _ _ fun c => ?_
    simp only [φ.map_rel_iff']
  unfold gC4
  have hred : ∀ {k : ℕ} (H : SimpleGraph (Fin k)),
      (∑ u : Fin k, ∑ v : Fin k, if u ≠ v then gCN H u v * (gCN H u v - 1) else 0) =
      ∑ a : {x : Fin k // x ∈ activeVerts H}, ∑ b : {x : Fin k // x ∈ activeVerts H},
        if a ≠ b then gCN H a.1 b.1 * (gCN H a.1 b.1 - 1) else 0 := by
    intro k H
    rw [← Finset.sum_subset (Finset.subset_univ (activeVerts H))]
    · rw [← Finset.sum_attach (activeVerts H)]; congr 1; ext a
      rw [← Finset.sum_subset (Finset.subset_univ (activeVerts H))]
      · rw [← Finset.sum_attach (activeVerts H)]; congr 1; ext b
        have hiff : (a.1 ≠ b.1) ↔ (a ≠ b) := not_congr Subtype.ext_iff.symm
        exact if_congr hiff rfl rfl
      · intro v _ hv; simp [hcn_zero_r H hv]
    · intro u _ hu; apply Finset.sum_eq_zero; intro v _; simp [hcn_zero_l H hu]
  rw [hred F, hred G]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun a => ?_
  refine Fintype.sum_equiv φ.toEquiv _ _ fun b => ?_
  have hne : (a ≠ b) ↔ (φ.toEquiv a ≠ φ.toEquiv b) := not_congr φ.toEquiv.injective.eq_iff.symm
  rw [if_congr hne (by rw [hcn_eq a b]) rfl]

-- Embed any F : SimpleGraph (Fin n) with ≤ 5 edges into Fin 10 via ActiveIso!
private lemma mem_activeVerts_iff_exists_adj {k : ℕ} (H : SimpleGraph (Fin k)) (u : Fin k) :
    u ∈ activeVerts H ↔ ∃ v : Fin k, H.Adj u v := by
  constructor
  · intro hu
    simp only [activeVerts, Finset.mem_filter, mem_univ, true_and] at hu
    have hcard : 0 < (H.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree H u]; exact hu
    rcases Finset.card_pos.mp hcard with ⟨v, hv⟩
    exact ⟨v, (SimpleGraph.mem_neighborFinset H u v).mp hv⟩
  · rintro ⟨v, huv⟩
    exact mem_activeVerts_of_adj huv

private lemma gP_one_eq_two_edgeCard {n : ℕ} (F : SimpleGraph (Fin n)) :
    gP F 1 = 2 * (F.edgeFinset.card : ℤ) := by
  unfold gP gDeg
  simp only [pow_one, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  push_cast; ring

private lemma active_embed_fin10 {n : ℕ} (F : SimpleGraph (Fin n)) (hg : gP F 1 ≤ 10) :
    ∃ F10 : SimpleGraph (Fin 10), F10.edgeFinset.card ≤ 5 ∧ Nonempty (ActiveIso F F10) := by
  have he : F.edgeFinset.card ≤ 5 := by
    have := gP_one_eq_two_edgeCard F; omega
  have hm : (activeVerts F).card ≤ 10 := by
    have := activeVerts_card_le F; omega
  generalize hm_eq : (activeVerts F).card = m at hm
  obtain ⟨e⟩ : Nonempty ({v : Fin n // v ∈ activeVerts F} ≃ Fin m) :=
    ⟨(activeVerts F).equivFin.trans (finCongr hm_eq)⟩
  let F10 : SimpleGraph (Fin 10) :=
    { Adj := fun x y => ∃ hx : x.val < m, ∃ hy : y.val < m,
        F.Adj (e.symm ⟨x.val, hx⟩).1 (e.symm ⟨y.val, hy⟩).1
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => F.loopless.irrefl _ h⟩ }
  have hact10 : ∀ x : Fin 10, x ∈ activeVerts F10 ↔ x.val < m := by
    intro x
    rw [mem_activeVerts_iff_exists_adj]
    constructor
    · rintro ⟨_, hx, _, _⟩; exact hx
    · intro hx
      set u := e.symm ⟨x.val, hx⟩
      rcases (mem_activeVerts_iff_exists_adj F u.1).mp u.2 with ⟨v, huv⟩
      have hv_act : v ∈ activeVerts F := mem_activeVerts_of_adj huv.symm
      set y : Fin 10 := ⟨(e ⟨v, hv_act⟩).val, Nat.lt_of_lt_of_le (e ⟨v, hv_act⟩).isLt hm⟩
      refine ⟨y, hx, (e ⟨v, hv_act⟩).isLt, ?_⟩
      simpa [u, y] using huv
  let φ : ActiveIso F F10 :=
    { toEquiv :=
        { toFun := fun a => ⟨⟨(e a).val, Nat.lt_of_lt_of_le (e a).isLt hm⟩,
            (hact10 _).mpr (e a).isLt⟩
          invFun := fun b => e.symm ⟨b.1.val, (hact10 b.1).mp b.2⟩
          left_inv := fun a => by simp
          right_inv := fun b => by apply Subtype.ext; apply Fin.ext; simp }
      map_rel_iff' := fun a b => by
        constructor
        · rintro ⟨_, _, h⟩; simpa using h
        · intro h; refine ⟨(e a).isLt, (e b).isLt, ?_⟩; simpa using h }
  have hedge : ∀ (H : SimpleGraph (Fin 10)), ActiveIso F H → H.edgeFinset.card ≤ 5 := by
    intro H ψ
    have h1 := ψ.gP_eq (r := 1) (by omega)
    have hH := gP_one_eq_two_edgeCard H
    omega
  exact ⟨F10, hedge F10 φ, ⟨φ⟩⟩

-- Part D.2: canonGraph, one-edge extension soundness, Fin 10 classification, and invariant match!
-- (Intended to be appended inside namespace / after Table46 + PartDActive definitions.)

private def canonGraph (idx : Fin 46) : SimpleGraph (Fin 10) where
  Adj u v := canonAdj idx u v = true
  symm := ⟨fun u v h => by rw [canonAdj_symm idx v u]; exact h⟩
  loopless := ⟨fun u h => by rw [canonAdj_irrefl idx u] at h; exact Bool.false_ne_true h⟩

private lemma edgeListAdj_cons (a b u v : Fin 10) (es : List (Fin 10 × Fin 10)) :
    edgeListAdj ((a, b) :: es) u v = true ↔
      ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∨ edgeListAdj es u v = true := by
  simp [edgeListAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

private lemma canonGraph_adj_lt_active (idx : Fin 46) {u v : Fin 10} (h : (canonGraph idx).Adj u v) :
    u.val < canonActive idx ∧ v.val < canonActive idx := by
  have hb : canonBoundsOk idx = true := canonBounds_ok idx
  unfold canonBoundsOk at hb
  rw [List.all_eq_true] at hb
  change edgeListAdj (canonEdges idx) u v = true at h
  unfold edgeListAdj at h
  rw [List.any_eq_true] at h
  rcases h with ⟨e, he_mem, he_eq⟩
  have hbe := hb e he_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbe
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he_eq
  rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma canonGraph_perm_iso_of_fix_active (idx : Fin 46) (τ : Equiv.Perm (Fin 10))
    (hfix : ∀ x : Fin 10, x.val < canonActive idx → τ x = x) :
    ∀ u v : Fin 10, (canonGraph idx).Adj (τ u) (τ v) ↔ (canonGraph idx).Adj u v := by
  have hfix_inv : ∀ x : Fin 10, x.val < canonActive idx → τ.symm x = x := by
    intro x hx
    have := hfix x hx
    exact (τ.symm_apply_eq.mpr this.symm)
  intro u v
  constructor
  · intro h
    rcases canonGraph_adj_lt_active idx h with ⟨hu, hv⟩
    have hu' : u = τ u := by simpa [hfix_inv (τ u) hu] using (τ.symm_apply_apply u).symm
    have hv' : v = τ v := by simpa [hfix_inv (τ v) hv] using (τ.symm_apply_apply v).symm
    rwa [hu', hv']
  · intro h
    rcases canonGraph_adj_lt_active idx h with ⟨hu, hv⟩
    rwa [hfix u hu, hfix v hv]

private lemma canonGraph_step_reduced (idx : Fin 20) (a b : Fin 10)
    (hlt : a.val < b.val)
    (hred : b.val < canonActive ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩ ∨
      (a.val < canonActive ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩ ∧
        b.val = canonActive ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩) ∨
      (a.val = canonActive ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩ ∧
        b.val = canonActive ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩ + 1))
    (hnadj : ¬ (canonGraph ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩).Adj a b) :
    ∃ tgt : Fin 46, Nonempty
      ((canonGraph ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩ ⊔
        SimpleGraph.fromEdgeSet {s(a, b)}) ≃g canonGraph tgt) := by
  set idx46 : Fin 46 := ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩
  have hok := checkAllTrans_ok idx a b
  unfold checkOneTrans at hok
  have hcond : (a.val < b.val &&
      ((b.val < canonActive idx46) || (a.val < canonActive idx46 && b.val == canonActive idx46) ||
        (a.val == canonActive idx46 && b.val == canonActive idx46 + 1))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hlt, by rcases hred with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩
  have hna : canonAdj idx46 a b = false := by
    cases h : canonAdj idx46 a b
    · rfl
    · exact absurd h hnadj
  simp only [idx46, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hna] at hok
  cases hlu : transLookup idx.val a.val b.val with
  | none => rw [hlu] at hok; dsimp only at hok; exact absurd hok (by decide)
  | some val =>
    rcases val with ⟨tgt, p, inv⟩
    rw [hlu] at hok
    dsimp only at hok
    by_cases htgt : tgt < 46
    · rw [dif_pos htgt] at hok
      set tgt46 : Fin 46 := ⟨tgt, htgt⟩
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨⟨hbij, hfwd⟩, hbwd⟩
      have hleft : Function.LeftInverse (applyPerm inv) (applyPerm p) := by
        intro x; exact (hbij x (List.mem_finRange x)).1
      have hright : Function.RightInverse (applyPerm inv) (applyPerm p) := by
        intro x; exact (hbij x (List.mem_finRange x)).2
      let e : Fin 10 ≃ Fin 10 :=
        { toFun := applyPerm p, invFun := applyPerm inv, left_inv := hleft, right_inv := hright }
      have hedge_fwd : ∀ u v : Fin 10,
          edgeListAdj ((a, b) :: canonEdges idx46) u v = true →
          canonAdj tgt46 (e u) (e v) = true := by
        intro u v huv
        unfold edgeListAdj at huv
        rw [List.any_eq_true] at huv
        rcases huv with ⟨ed, hed_mem, hed_eq⟩
        have hf := hfwd ed hed_mem
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hed_eq
        rcases hed_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hf
        · rw [canonAdj_symm tgt46 (e ed.2) (e ed.1)]; exact hf
      have hedge_bwd : ∀ u v : Fin 10,
          canonAdj tgt46 u v = true →
          edgeListAdj ((a, b) :: canonEdges idx46) (e.symm u) (e.symm v) = true := by
        intro u v huv
        change edgeListAdj (canonEdges tgt46) u v = true at huv
        unfold edgeListAdj at huv
        rw [List.any_eq_true] at huv
        rcases huv with ⟨ed, hed_mem, hed_eq⟩
        have hb := hbwd ed hed_mem
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hed_eq
        rcases hed_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb
        · unfold edgeListAdj at hb ⊢
          rw [List.any_eq_true] at hb ⊢
          rcases hb with ⟨ed', hed', hcond'⟩
          refine ⟨ed', hed', ?_⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond' ⊢
          tauto
      refine ⟨tgt46, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
      intro u v
      have hsup_iff : (canonGraph idx46 ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Adj u v ↔
          edgeListAdj ((a, b) :: canonEdges idx46) u v = true := by
        rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
          Sym2.eq_iff, edgeListAdj_cons]
        have hab : a ≠ b := fun h => by subst h; omega
        constructor
        · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
          · exact Or.inr h
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩
          · exact Or.inl h
      rw [hsup_iff]
      constructor
      · intro h
        have hb := hedge_bwd (e u) (e v) h
        simpa using hb
      · intro h
        exact hedge_fwd u v h
    · rw [dif_neg htgt] at hok; exact absurd hok (by decide)

private lemma canonGraph_step (idx : Fin 20) (a b : Fin 10) (hab : a ≠ b)
    (hnadj : ¬ (canonGraph ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩).Adj a b) :
    ∃ tgt : Fin 46, Nonempty
      ((canonGraph ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩ ⊔
        SimpleGraph.fromEdgeSet {s(a, b)}) ≃g canonGraph tgt) := by
  -- WLOG a.val < b.val
  suffices hlt_case : ∀ a b : Fin 10, a.val < b.val →
      ¬ (canonGraph ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩).Adj a b →
      ∃ tgt : Fin 46, Nonempty
        ((canonGraph ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩ ⊔
          SimpleGraph.fromEdgeSet {s(a, b)}) ≃g canonGraph tgt) by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact hlt_case a b h hnadj
    · have heq : s(a, b) = s(b, a) := Sym2.eq_swap
      rw [heq]
      exact hlt_case b a h (fun h' => hnadj h'.symm)
  intro a b hlt hnadj
  set idx46 : Fin 46 := ⟨idx.val, Nat.lt_trans idx.isLt (by decide)⟩
  set m := canonActive idx46
  have hm8 : m ≤ 8 := canonActive_le_8 idx
  -- Find automorphism τ fixing < m that maps {a, b} to a reduced pair {a', b'}!
  have hex : ∃ (τ : Equiv.Perm (Fin 10)) (a' b' : Fin 10),
      (∀ x : Fin 10, x.val < m → τ x = x) ∧
      τ a = a' ∧ τ b = b' ∧ a'.val < b'.val ∧
      (b'.val < m ∨ (a'.val < m ∧ b'.val = m) ∨ (a'.val = m ∧ b'.val = m + 1)) := by
    by_cases hb : b.val < m
    · exact ⟨1, a, b, fun _ _ => rfl, rfl, rfl, hlt, Or.inl hb⟩
    · by_cases ha : a.val < m
      · set mFin : Fin 10 := ⟨m, by omega⟩
        have hmFin : mFin.val = m := rfl
        refine ⟨Equiv.swap b mFin, a, mFin, ?_, ?_, ?_, ?_, Or.inr (Or.inl ⟨ha, rfl⟩)⟩
        · intro x hx
          exact Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; omega)
            (fun h => by have := congrArg Fin.val h; omega)
        · exact Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; omega)
            (fun h => by have := congrArg Fin.val h; omega)
        · exact Equiv.swap_apply_left b mFin
        · exact ha
      · set mFin : Fin 10 := ⟨m, by omega⟩
        set m1Fin : Fin 10 := ⟨m + 1, by omega⟩
        have hmFin : mFin.val = m := rfl
        have hm1Fin : m1Fin.val = m + 1 := rfl
        set τ1 := Equiv.swap a mFin
        set b1 := τ1 b
        have hb1_ge : m + 1 ≤ b1.val := by
          by_cases hbm : b = mFin
          · have hbv : b.val = m := by rw [hbm]
            omega
          · have hba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
            have : b1 = b := Equiv.swap_apply_of_ne_of_ne hba hbm
            have : b.val ≠ m := fun h => hbm (Fin.ext h)
            omega
        set τ2 := Equiv.swap b1 m1Fin
        refine ⟨τ2 * τ1, mFin, m1Fin, ?_, ?_, ?_, by simp [mFin, m1Fin], Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        · intro x hx
          have h1 : τ1 x = x := Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; omega)
            (fun h => by have := congrArg Fin.val h; omega)
          have h2 : τ2 x = x := Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; omega)
            (fun h => by have := congrArg Fin.val h; omega)
          simp [h1, h2]
        · have h1 : τ1 a = mFin := Equiv.swap_apply_left a mFin
          have h2 : τ2 mFin = mFin := Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; omega)
            (fun h => by have := congrArg Fin.val h; omega)
          simp [h1, h2]
        · simp [b1, τ2]
  rcases hex with ⟨τ, a', b', hfix, hτa, hτb, hlt', hred'⟩
  have hauto := canonGraph_perm_iso_of_fix_active idx46 τ hfix
  have hnadj' : ¬ (canonGraph idx46).Adj a' b' := by
    rw [← hτa, ← hτb, hauto a b]; exact hnadj
  rcases canonGraph_step_reduced idx a' b' hlt' hred' hnadj' with ⟨tgt, ⟨iso2⟩⟩
  let iso1 : (canonGraph idx46 ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) ≃g
      (canonGraph idx46 ⊔ SimpleGraph.fromEdgeSet {s(a', b')}) :=
    { toEquiv := τ
      map_rel_iff' := fun {u v} => by
        change (canonGraph idx46 ⊔ SimpleGraph.fromEdgeSet {s(a', b')}).Adj (τ u) (τ v) ↔
          (canonGraph idx46 ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Adj u v
        rw [← hτa, ← hτb]
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
          Sym2.eq_iff, ne_eq, hauto u v, τ.injective.eq_iff] }
  exact ⟨tgt, ⟨iso1.trans iso2⟩⟩

-- Connecting listSumInt / deg10 / compInvRaw to Finset sums gP, gM2, gK3, gT1, gC4 on canonGraph idx
private lemma listSumInt_eq_sum (l : List ℤ) : listSumInt l = l.sum := by
  have hgen : ∀ (acc : ℤ) (xs : List ℤ), xs.foldl (· + ·) acc = acc + xs.sum := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => simp [List.foldl, ih, add_assoc]
  simpa [listSumInt] using hgen 0 l

private lemma listSumInt_finRange (f : Fin 10 → ℤ) :
    listSumInt ((List.finRange 10).map f) = ∑ v : Fin 10, f v := by
  rw [listSumInt_eq_sum, Fin.sum_univ_def]

private lemma deg10_eq_gDeg (idx : Fin 46) (v : Fin 10) :
    deg10 idx v = gDeg (canonGraph idx) v := by
  unfold deg10
  rw [← sum_ind_eq_gDeg]
  have h1 : (Int.ofNat ((List.finRange 10).filter (fun w => canonAdj idx v w)).length : ℤ) =
      ∑ w : Fin 10, ind (canonGraph idx) v w := by
    rw [Fin.sum_univ_def]
    have hgen : ∀ (l : List (Fin 10)),
        ((l.filter (fun w => canonAdj idx v w)).length : ℤ) =
        (l.map (fun w => ind (canonGraph idx) v w)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, ← ih]
        cases h : canonAdj idx v x
        · have hnot : ¬ (canonGraph idx).Adj v x := by
            change ¬ (canonAdj idx v x = true); simp [h]
          have hind : ind (canonGraph idx) v x = 0 := by unfold ind; simp [hnot]
          simp [List.filter, h, hind]
        · have hyes : (canonGraph idx).Adj v x := h
          have hind : ind (canonGraph idx) v x = 1 := by unfold ind; simp [hyes]
          simp [List.filter, h, hind]; ring
    simpa using hgen (List.finRange 10)
  exact h1

private lemma canonGraph_invs (idx : Fin 46) :
    gP (canonGraph idx) 1 = 2 * (canonInv idx).e ∧
    gP (canonGraph idx) 2 = (canonInv idx).s2 ∧
    gP (canonGraph idx) 3 = (canonInv idx).s3 ∧
    gK3 (canonGraph idx) = 6 * (canonInv idx).k3 ∧
    gP (canonGraph idx) 4 = (canonInv idx).s4 ∧
    gM2 (canonGraph idx) = 2 * (canonInv idx).m2 ∧
    gT1 (canonGraph idx) = 6 * (canonInv idx).t1 ∧
    gC4 (canonGraph idx) = 8 * (canonInv idx).c4 := by
  have hraw := compInvRaw_eq idx
  have h1 : (compInvRaw idx).e = gP (canonGraph idx) 1 := by
    unfold compInvRaw gP
    dsimp only
    rw [listSumInt_finRange]
    congr 1; ext v; rw [deg10_eq_gDeg, pow_one]
  have h2 : (compInvRaw idx).s2 = gP (canonGraph idx) 2 := by
    unfold compInvRaw gP
    dsimp only
    rw [listSumInt_finRange]
    congr 1; ext v; rw [deg10_eq_gDeg]; ring
  have h3 : (compInvRaw idx).s3 = gP (canonGraph idx) 3 := by
    unfold compInvRaw gP
    dsimp only
    rw [listSumInt_finRange]
    congr 1; ext v; rw [deg10_eq_gDeg]; ring
  have h4 : (compInvRaw idx).s4 = gP (canonGraph idx) 4 := by
    unfold compInvRaw gP
    dsimp only
    rw [listSumInt_finRange]
    congr 1; ext v; rw [deg10_eq_gDeg]; ring
  have hm2 : (compInvRaw idx).m2 = gM2 (canonGraph idx) := by
    unfold compInvRaw gM2
    dsimp only
    rw [listSumInt_finRange]
    congr 1; ext u; rw [listSumInt_finRange]
    congr 1; ext v; rw [deg10_eq_gDeg, deg10_eq_gDeg]
    cases h : canonAdj idx u v
    · have hna : ¬ (canonGraph idx).Adj u v := by change ¬ (canonAdj idx u v = true); simp [h]
      simp [hna]
    · have ha : (canonGraph idx).Adj u v := h
      simp [ha]
  have hk3 : (compInvRaw idx).k3 = gK3 (canonGraph idx) := by
    unfold compInvRaw gK3
    dsimp only
    rw [listSumInt_finRange]
    congr 1; ext u; rw [listSumInt_finRange]
    congr 1; ext v
    cases h1' : canonAdj idx u v
    · have hna : ¬ (canonGraph idx).Adj u v := by change ¬ (canonAdj idx u v = true); simp [h1']
      simp [hna]
    · have ha1 : (canonGraph idx).Adj u v := h1'
      simp only [↓reduceIte, ha1, true_and]
      rw [listSumInt_finRange]
      congr 1; ext w
      cases h2' : canonAdj idx v w <;> cases h3' : canonAdj idx w u
      all_goals
        simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        have : ((canonGraph idx).Adj v w ∧ (canonGraph idx).Adj w u) ↔
            (canonAdj idx v w = true ∧ canonAdj idx w u = true) := Iff.rfl
        simp [this, h2', h3']
  have ht1 : (compInvRaw idx).t1 = gT1 (canonGraph idx) := by
    unfold compInvRaw gT1
    dsimp only
    rw [listSumInt_finRange]
    congr 1; ext u; rw [listSumInt_finRange]
    congr 1; ext v
    cases h1' : canonAdj idx u v
    · have hna : ¬ (canonGraph idx).Adj u v := by change ¬ (canonAdj idx u v = true); simp [h1']
      simp [hna]
    · have ha1 : (canonGraph idx).Adj u v := h1'
      simp only [↓reduceIte, ha1, true_and]
      rw [listSumInt_finRange]
      congr 1; ext w
      rw [deg10_eq_gDeg, deg10_eq_gDeg, deg10_eq_gDeg]
      cases h2' : canonAdj idx v w <;> cases h3' : canonAdj idx w u
      all_goals
        simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        have : ((canonGraph idx).Adj v w ∧ (canonGraph idx).Adj w u) ↔
            (canonAdj idx v w = true ∧ canonAdj idx w u = true) := Iff.rfl
        simp [this, h2', h3']
  have hc4 : (compInvRaw idx).c4 = gC4 (canonGraph idx) := by
    unfold compInvRaw gC4
    dsimp only
    rw [listSumInt_finRange]
    congr 1; ext u; rw [listSumInt_finRange]
    congr 1; ext v
    have hcn_match : (Int.ofNat ((List.finRange 10).filter (fun w => canonAdj idx u w && canonAdj idx v w)).length : ℤ) =
        gCN (canonGraph idx) u v := by
      unfold gCN
      rw [Fin.sum_univ_def]
      have hgen : ∀ (l : List (Fin 10)),
          ((l.filter (fun w => canonAdj idx u w && canonAdj idx v w)).length : ℤ) =
          (l.map (fun w => if (canonGraph idx).Adj u w ∧ (canonGraph idx).Adj v w then (1 : ℤ) else 0)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          cases h1' : canonAdj idx u x <;> cases h2' : canonAdj idx v x
          all_goals
            have hiff : ((canonGraph idx).Adj u x ∧ (canonGraph idx).Adj v x) ↔
                (canonAdj idx u x = true ∧ canonAdj idx v x = true) := Iff.rfl
            simp [List.filter, hiff, h1', h2', ih]
            try ring
      simpa using hgen (List.finRange 10)
    by_cases huv : u = v
    · subst huv; simp
    · have hne : (u != v) = true := by simp [huv]
      simp only [hne, ↓reduceIte, huv, ne_eq, not_false_eq_true, hcn_match]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1, hraw]
  · rw [← h2, hraw]
  · rw [← h3, hraw]
  · rw [← hk3, hraw]
  · rw [← h4, hraw]
  · rw [← hm2, hraw]
  · rw [← ht1, hraw]
  · rw [← hc4, hraw]

-- Classify every SimpleGraph (Fin 10) with at most 5 edges to one of the 46 canonical graphs!
private lemma fin10_classify :
    ∀ k : ℕ, k ≤ 5 → ∀ F : SimpleGraph (Fin 10), F.edgeFinset.card = k →
      ∃ idx : Fin 46, Nonempty (F ≃g canonGraph idx) := by
  intro k
  induction k with
  | zero =>
    intro _ F hcard
    refine ⟨(0 : Fin 46), ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩⟩
    intro u v
    have hemp : F.edgeFinset = ∅ := Finset.card_eq_zero.mp hcard
    have hna : ¬ F.Adj u v := by
      intro h
      have hmem : s(u, v) ∈ F.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr h
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    have hna0 : ¬ (canonGraph (0 : Fin 46)).Adj u v := by
      change ¬ (canonAdj (0 : Fin 46) u v = true); simp [canonAdj, canonEdges, edgeListAdj]
    simp [hna, hna0]
  | succ k ih =>
    intro hk F hcard
    have hne : F.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨e, he_mem⟩
    induction e using Sym2.ind with
    | _ a b =>
    have hab_adj : F.Adj a b := SimpleGraph.mem_edgeFinset.mp he_mem
    have hab : a ≠ b := F.ne_of_adj hab_adj
    let F' : SimpleGraph (Fin 10) := F.deleteEdges {s(a, b)}
    have hF_eq : F = F' ⊔ SimpleGraph.fromEdgeSet {s(a, b)} := by
      ext u v
      simp only [F', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      constructor
      · intro huv
        by_cases heq : s(u, v) = s(a, b)
        · exact Or.inr ⟨heq, F.ne_of_adj huv⟩
        · exact Or.inl ⟨huv, heq⟩
      · rintro (⟨huv, _⟩ | ⟨heq, _⟩)
        · exact huv
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab_adj
          · exact hab_adj.symm
    have hF'_card : F'.edgeFinset.card = k := by
      have hsub : F'.edgeFinset = F.edgeFinset.erase s(a, b) := by
        ext x
        simp only [F', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_diff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
      rw [hsub, Finset.card_erase_of_mem he_mem, hcard]; omega
    rcases ih (by omega) F' (by convert hF'_card) with ⟨idx, ⟨iso⟩⟩
    -- Show idx.val < 20 since (canonInv idx).e = k < 5
    have hidx_lt : idx.val < 20 := by
      apply canonEdgeCount_lt5 idx
      have hgP := (ActiveIso.ofIso iso).gP_eq (r := 1) (by omega)
      have h1 := (canonGraph_invs idx).1
      have hF'1 : ∀ (H : SimpleGraph (Fin 10)), H.edgeFinset.card = k → gP H 1 = 2 * (k : ℤ) := by
        intro H hH
        unfold gP gDeg
        simp only [pow_one, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges, hH]
        push_cast; ring
      have hF'1_eq := hF'1 F' (by convert hF'_card)
      omega
    have hnadj_F' : ¬ F'.Adj a b := by
      simp [F', SimpleGraph.deleteEdges_adj]
    have hnadj_c : ¬ (canonGraph idx).Adj (iso a) (iso b) := by
      rwa [iso.map_rel_iff]
    have hstep := canonGraph_step ⟨idx.val, hidx_lt⟩ (iso a) (iso b)
      (fun h => hab (iso.injective h)) hnadj_c
    rcases hstep with ⟨tgt, ⟨iso_step⟩⟩
    let iso_sup : F ≃g (canonGraph idx ⊔ SimpleGraph.fromEdgeSet {s(iso a, iso b)}) :=
      { toEquiv := iso.toEquiv
        map_rel_iff' := fun {u v} => by
          change (canonGraph idx ⊔ SimpleGraph.fromEdgeSet {s(iso.toEquiv a, iso.toEquiv b)}).Adj
            (iso.toEquiv u) (iso.toEquiv v) ↔ F.Adj u v
          rw [hF_eq]
          simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
            Sym2.eq_iff, ne_eq, iso.map_rel_iff', iso.toEquiv.injective.eq_iff] }
    exact ⟨tgt, ⟨iso_sup.trans iso_step⟩⟩

-- Part E: Final Assembly — difference equations, separation soundness, and OMA.solution!

private lemma chi2_eq_chi4_of_extreme {n j : ℕ} (hn : 4 ≤ n) (hj : j = 0 ∨ j = n - 1) :
    chi2 n j = chi4 n j := by
  have h2 := chi2_ratio (by omega : 2 ≤ n) (j := j)
  have h4 := chi4_ratio hn (j := j)
  have hpos : (0 : ℤ) < ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  rcases hj with rfl | rfl
  · have hmul : ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * chi2 n 0 =
        ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * chi4 n 0 := by
      have h2' : ((n : ℤ) - 1) * chi2 n 0 = ((n : ℤ) - 1) * chi0 n 0 := by simpa using h2
      have h4' : ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * chi4 n 0 =
          ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * chi0 n 0 := by
        simp only [Nat.cast_zero, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h4
        linear_combination h4
      linear_combination ((n : ℤ) - 2) * ((n : ℤ) - 3) * h2' - h4'
    exact mul_left_cancel₀ (ne_of_gt hpos) hmul
  · have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hcast] at h2 h4
    have hmul : ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * chi2 n (n - 1) =
        ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * chi4 n (n - 1) := by
      linear_combination ((n : ℤ) - 2) * ((n : ℤ) - 3) * h2 - h4
    exact mul_left_cancel₀ (ne_of_gt hpos) hmul

private lemma hookPoly_eq_implies_card_eq {n m j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n - 1)
    {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)} (hpoly : hookPoly H j = hookPoly G j) :
    m = n := by
  have hpos_n : 0 < chi0 n j := chi0_pos hj
  have hnm : n ≤ m := by
    by_contra hlt
    push Not at hlt
    have h1 := hookPoly_coeff_n hn G j
    have h2 := hookPoly_coeff_gt H j n hlt
    rw [hpoly] at h2
    linarith
  have hmn : m ≤ n := by
    by_contra hlt
    push Not at hlt
    have h1 := hookPoly_coeff_n (by omega : 1 ≤ m) H j
    have h2 := hookPoly_coeff_gt G j m hlt
    have hpos_m : 0 < chi0 m j := chi0_pos (by omega)
    rw [hpoly] at h1
    linarith
  omega

private def compl_iso_of_iso {n : ℕ} {F1 F2 : SimpleGraph (Fin n)} (e : F1 ≃g F2) :
    F1ᶜ ≃g F2ᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {a b} => by
    simp only [SimpleGraph.compl_adj, ne_eq, e.toEquiv.injective.eq_iff, e.map_rel_iff']

private lemma gP_one_le_ten_of_compl {n : ℕ} (G : SimpleGraph (Fin n))
    (h : (Gᶜ).edgeFinset.card ≤ 5) : gP Gᶜ 1 ≤ 10 := by
  rw [gP_one_eq_two_edgeCard Gᶜ]
  have h2 : 2 * ((Gᶜ).edgeFinset.card : ℤ) ≤ 10 := by omega
  convert h2

private lemma bool_if_true_else {c rest : Bool} (h : (if c then true else rest) = true) :
    c = true ∨ rest = true := by
  cases c <;> simp_all

private lemma sepPair_cases (i1 i2 : Fin 46) (hne : i1 ≠ i2) :
    let a := canonInv i1
    let b := canonInv i2
    let dE := b.e - a.e
    let dS2 := b.s2 - a.s2
    let dS3 := b.s3 - a.s3
    let dK3 := b.k3 - a.k3
    let dS4 := b.s4 - a.s4
    let dM2 := b.m2 - a.m2
    let dT1 := b.t1 - a.t1
    let dC4 := b.c4 - a.c4
    dE ≠ 0 ∨ dS2 ≠ 0 ∨ (dK3 = 0 ∧ dS3 ≠ 0) ∨
    (dK3 > 0 ∧ ¬ (6 * dK3 ≤ 8 * dS3 ∧ dS3 ≤ 6 * dK3)) ∨
    (dK3 < 0 ∧ ¬ (6 * dK3 ≤ dS3 ∧ 8 * dS3 ≤ 6 * dK3)) ∨
    (dS3 = 0 ∧ dK3 = 0 ∧ dS4 = 0 ∧ dT1 = 0 ∧ dC4 = 0 ∧ dM2 ≠ 0) ∨
    (dS3 = 0 ∧ dK3 = 0 ∧ dS4 = 0 ∧ dT1 = 0 ∧ dC4 = dM2 ∧ dM2 ≠ 0) ∨
    (dS3 = -6 ∧ dK3 = -1 ∧ dS4 = -36 ∧ dM2 = 0 ∧ dT1 = -7 ∧ dC4 = 0) ∨
    (dS3 = 6 ∧ dK3 = 1 ∧ dS4 = 36 ∧ dM2 = 0 ∧ dT1 = 7 ∧ dC4 = 0) := by
  have hsep := sepPair_ok i1 i2
  unfold sepPair at hsep
  have hbeq : (i1 == i2) = false := beq_false_of_ne hne
  rw [hbeq, if_neg (by decide)] at hsep
  generalize canonInv i1 = a at hsep ⊢
  generalize canonInv i2 = b at hsep ⊢
  dsimp only at hsep ⊢
  rcases bool_if_true_else hsep with h1 | hsep
  · left; simpa [bne_iff_ne] using h1
  rcases bool_if_true_else hsep with h2 | hsep
  · right; left; simpa [bne_iff_ne] using h2
  rcases bool_if_true_else hsep with h3 | hsep
  · right; right; left
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h3; exact h3
  rcases bool_if_true_else hsep with h4 | hsep
  · right; right; right; left
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not] at h4
    exact ⟨h4.1, fun ⟨p, q⟩ => h4.2.elim (fun np => np p) (fun nq => nq q)⟩
  rcases bool_if_true_else hsep with h5 | hsep
  · right; right; right; right; left
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not] at h5
    exact ⟨h5.1, fun ⟨p, q⟩ => h5.2.elim (fun np => np p) (fun nq => nq q)⟩
  rcases bool_if_true_else hsep with h6 | hsep
  · right; right; right; right; right; left
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h6
    exact ⟨h6.1.1.1.1.1, h6.1.1.1.1.2, h6.1.1.1.2, h6.1.1.2, h6.1.2, h6.2⟩
  rcases bool_if_true_else hsep with h7 | hsep
  · right; right; right; right; right; right; left
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h7
    exact ⟨h7.1.1.1.1.1, h7.1.1.1.1.2, h7.1.1.1.2, h7.1.1.2, h7.1.2, h7.2⟩
  rcases bool_if_true_else hsep with h8 | hsep
  · right; right; right; right; right; right; right; left
    simp only [Bool.and_eq_true, beq_iff_eq] at h8
    exact ⟨h8.1.1.1.1.1, h8.1.1.1.1.2, h8.1.1.1.2, h8.1.1.2, h8.1.2, h8.2⟩
  rcases bool_if_true_else hsep with h9 | hsep
  · right; right; right; right; right; right; right; right
    simp only [Bool.and_eq_true, beq_iff_eq] at h9
    exact ⟨h9.1.1.1.1.1, h9.1.1.1.1.2, h9.1.1.1.2, h9.1.1.2, h9.1.2, h9.2⟩
  exact absurd hsep (by decide)

private lemma eq_of_diff_eqs {n j : ℕ} (hn : 8 ≤ n) (hj : j ≤ n - 1) (e1 : ℤ)
    (i1 i2 : Fin 46) (a b : GraphInv) (ha_eq : a = canonInv i1) (hb_eq : b = canonInv i2)
    (hdE : b.e - a.e = 0) (hdS2 : b.s2 - a.s2 = 0)
    (hdiff3 : chi0 n j * (b.s3 - a.s3) = 6 * chi3 n j * (b.k3 - a.k3))
    (hdiff4 :
      chi0 n j * ((24 * ((n : ℤ) - 1) - 8 * e1) * (b.s3 - a.s3) - 6 * (b.s4 - a.s4)) +
      24 * chi2 n j * (- (b.s3 - a.s3) - (b.m2 - a.m2)) -
      24 * chi3 n j * ((6 * ((n : ℤ) - 1) - 2 * e1) * (b.k3 - a.k3) +
        (b.s3 - a.s3) + 4 * (b.m2 - a.m2) - 2 * (b.t1 - a.t1)) +
      24 * chi4 n j * (2 * (b.c4 - a.c4) - 2 * (b.m2 - a.m2) + 6 * (b.k3 - a.k3)) = 0) :
    i1 = i2 := by
  by_contra hne
  have hchi0 : 0 < chi0 n j := chi0_pos hj
  rcases chi3_bounds hn hj with ⟨hlo3, hhi3⟩
  have hpos1 := chi2_add_four_chi3_pos hn hj
  have hpos2 := chi2_add_four_chi3_add_two_chi4_pos hn hj
  have hcases := sepPair_cases i1 i2 hne
  dsimp only at hcases
  rw [← ha_eq, ← hb_eq] at hcases
  generalize b.e - a.e = dE at hdE hcases
  generalize b.s2 - a.s2 = dS2 at hdS2 hcases
  generalize b.s3 - a.s3 = dS3 at hdiff3 hdiff4 hcases
  generalize b.k3 - a.k3 = dK3 at hdiff3 hdiff4 hcases
  generalize b.s4 - a.s4 = dS4 at hdiff4 hcases
  generalize b.m2 - a.m2 = dM2 at hdiff4 hcases
  generalize b.t1 - a.t1 = dT1 at hdiff4 hcases
  generalize b.c4 - a.c4 = dC4 at hdiff4 hcases
  rcases hcases with cE | cS2 | ⟨hk0, hs0⟩ | ⟨hkpos, hnot⟩ | ⟨hkneg, hnot⟩ |
    ⟨h1, h2, h3, h4, h5, hm2ne⟩ | ⟨h1, h2, h3, h4, h5, hm2ne⟩ |
    ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · exact cE hdE
  · exact cS2 hdS2
  · rw [hk0] at hdiff3
    have : chi0 n j * dS3 = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1; linarith; exact hs0 h1
  · have hb1 : chi0 n j * (6 * dK3) ≤ chi0 n j * (8 * dS3) := by
      have := mul_le_mul_of_nonneg_right hlo3 (by omega : (0 : ℤ) ≤ 6 * dK3)
      linarith
    have hb2 : chi0 n j * dS3 ≤ chi0 n j * (6 * dK3) := by
      have := mul_le_mul_of_nonneg_right hhi3 (by omega : (0 : ℤ) ≤ 6 * dK3)
      linarith
    exact hnot ⟨le_of_mul_le_mul_left hb1 hchi0, le_of_mul_le_mul_left hb2 hchi0⟩
  · have hb1 : chi0 n j * (6 * dK3) ≤ chi0 n j * dS3 := by
      have := mul_le_mul_of_nonpos_right hhi3 (by omega : 6 * dK3 ≤ (0 : ℤ))
      linarith
    have hb2 : chi0 n j * (8 * dS3) ≤ chi0 n j * (6 * dK3) := by
      have := mul_le_mul_of_nonpos_right hlo3 (by omega : 6 * dK3 ≤ (0 : ℤ))
      linarith
    exact hnot ⟨le_of_mul_le_mul_left hb1 hchi0, le_of_mul_le_mul_left hb2 hchi0⟩
  · rw [h1, h2, h3, h4, h5] at hdiff4
    have hprod : dM2 * (chi2 n j + 4 * chi3 n j + 2 * chi4 n j) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | h0; exact hm2ne h0; linarith
  · rw [h1, h2, h3, h4, h5] at hdiff4
    have hprod : dM2 * (chi2 n j + 4 * chi3 n j) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | h0; exact hm2ne h0; linarith
  · rw [h1, h2] at hdiff3
    have h3eq : chi3 n j = chi0 n j := by linarith
    have hjext : j = 0 ∨ j = n - 1 := (chi3_eq_chi0_iff hn hj).mp h3eq
    have h24 : chi2 n j = chi4 n j := chi2_eq_chi4_of_extreme (by omega) hjext
    rw [h1, h2, h3, h4, h5, h6, h3eq, h24] at hdiff4
    have hfin : 24 * chi0 n j = 0 := by linear_combination hdiff4
    linarith
  · rw [h1, h2] at hdiff3
    have h3eq : chi3 n j = chi0 n j := by linarith
    have hjext : j = 0 ∨ j = n - 1 := (chi3_eq_chi0_iff hn hj).mp h3eq
    have h24 : chi2 n j = chi4 n j := chi2_eq_chi4_of_extreme (by omega) hjext
    rw [h1, h2, h3, h4, h5, h6, h3eq, h24] at hdiff4
    have hfin : - 24 * chi0 n j = 0 := by linear_combination hdiff4
    linarith

private lemma main_proof : ∀ n k : ℕ, 7 < n → 1 ≤ k → k ≤ n → n ≠ 2 * k - 1 →
    ∀ G : SimpleGraph (Fin n), (Gᶜ).edgeFinset.card ≤ 5 →
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      hookPoly H (n - k) = hookPoly G (n - k) → Nonempty (G ≃g H) := by
  intro n k hn hk1 hkn _ G hGc m H hpoly
  set j := n - k
  have hj : j ≤ n - 1 := by omega
  have hm : m = n := hookPoly_eq_implies_card_eq (by omega) hj hpoly
  subst m
  set F1 := Gᶜ
  set F2 := Hᶜ
  have hF1c : F1ᶜ = G := compl_compl G
  have hF2c : F2ᶜ = H := compl_compl H
  have hchi0 : 0 < chi0 n j := chi0_pos hj
  -- Step 1: Extract gP G 1 = gP H 1, hence gP F1 1 = gP F2 1 and gP F2 1 <= 10
  have hc1 : (hookPoly H j).coeff (n - 1) = (hookPoly G j).coeff (n - 1) :=
    congrArg (fun p => p.coeff (n - 1)) hpoly
  rw [hookPoly_coeff_n_sub_1 (by omega), hookPoly_coeff_n_sub_1 (by omega)] at hc1
  have hgP1_GH : gP H 1 = gP G 1 := by
    have : chi0 n j * (gP H 1 - gP G 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | hdiff
    · linarith
    · linarith
  have hgP1_F : gP F2 1 = gP F1 1 := by
    have h1 := gP_compl_1 F1 (by omega : 1 ≤ n)
    have h2 := gP_compl_1 F2 (by omega : 1 ≤ n)
    rw [hF1c] at h1; rw [hF2c] at h2; linarith
  have hF1_gP1 : gP F1 1 ≤ 10 := gP_one_le_ten_of_compl G hGc
  have hF2_gP1 : gP F2 1 ≤ 10 := by rw [hgP1_F]; exact hF1_gP1
  -- Step 2: Extract gP G 2 = gP H 2, hence gP F1 2 = gP F2 2
  have hc2 : 2 * (hookPoly H j).coeff (n - 2) = 2 * (hookPoly G j).coeff (n - 2) :=
    congrArg (fun p => 2 * p.coeff (n - 2)) hpoly
  rw [hookPoly_coeff_n_sub_2 (by omega), hookPoly_coeff_n_sub_2 (by omega), hgP1_GH] at hc2
  have hgP2_GH : gP H 2 = gP G 2 := by
    have : chi0 n j * (gP H 2 - gP G 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | hdiff
    · linarith
    · linarith
  have hgP2_F : gP F2 2 = gP F1 2 := by
    have h1 := gP_compl_2 F1 (by omega : 1 ≤ n)
    have h2 := gP_compl_2 F2 (by omega : 1 ≤ n)
    rw [hF1c] at h1; rw [hF2c, hgP1_F] at h2; linarith
  -- Step 3: Classify F1 and F2 to canonical indices i1, i2 : Fin 46 via ActiveIso
  rcases active_embed_fin10 F1 hF1_gP1 with ⟨F1_10, hF1_10_card, ⟨φ1a⟩⟩
  rcases fin10_classify F1_10.edgeFinset.card hF1_10_card F1_10 rfl with ⟨i1, ⟨iso1⟩⟩
  let φ1 : ActiveIso F1 (canonGraph i1) := φ1a.trans (ActiveIso.ofIso iso1)
  rcases active_embed_fin10 F2 hF2_gP1 with ⟨F2_10, hF2_10_card, ⟨φ2a⟩⟩
  rcases fin10_classify F2_10.edgeFinset.card hF2_10_card F2_10 rfl with ⟨i2, ⟨iso2⟩⟩
  let φ2 : ActiveIso F2 (canonGraph i2) := φ2a.trans (ActiveIso.ofIso iso2)
  -- Express all 8 invariants of F1, F2 via opaque variables a, b
  obtain ⟨a, ha_eq⟩ : ∃ a : GraphInv, a = canonInv i1 := ⟨canonInv i1, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b : GraphInv, b = canonInv i2 := ⟨canonInv i2, rfl⟩
  have ha_inv := canonGraph_invs i1; rw [← ha_eq] at ha_inv
  have hb_inv := canonGraph_invs i2; rw [← hb_eq] at hb_inv
  have hF1_p1 : gP F1 1 = 2 * a.e := (φ1.gP_eq (by omega)).trans ha_inv.1
  have hF1_p2 : gP F1 2 = a.s2 := (φ1.gP_eq (by omega)).trans ha_inv.2.1
  have hF1_p3 : gP F1 3 = a.s3 := (φ1.gP_eq (by omega)).trans ha_inv.2.2.1
  have hF1_k3 : gK3 F1 = 6 * a.k3 := φ1.gK3_eq.trans ha_inv.2.2.2.1
  have hF1_p4 : gP F1 4 = a.s4 := (φ1.gP_eq (by omega)).trans ha_inv.2.2.2.2.1
  have hF1_m2 : gM2 F1 = 2 * a.m2 := φ1.gM2_eq.trans ha_inv.2.2.2.2.2.1
  have hF1_t1 : gT1 F1 = 6 * a.t1 := φ1.gT1_eq.trans ha_inv.2.2.2.2.2.2.1
  have hF1_c4 : gC4 F1 = 8 * a.c4 := φ1.gC4_eq.trans ha_inv.2.2.2.2.2.2.2
  have hF2_p1 : gP F2 1 = 2 * b.e := (φ2.gP_eq (by omega)).trans hb_inv.1
  have hF2_p2 : gP F2 2 = b.s2 := (φ2.gP_eq (by omega)).trans hb_inv.2.1
  have hF2_p3 : gP F2 3 = b.s3 := (φ2.gP_eq (by omega)).trans hb_inv.2.2.1
  have hF2_k3 : gK3 F2 = 6 * b.k3 := φ2.gK3_eq.trans hb_inv.2.2.2.1
  have hF2_p4 : gP F2 4 = b.s4 := (φ2.gP_eq (by omega)).trans hb_inv.2.2.2.2.1
  have hF2_m2 : gM2 F2 = 2 * b.m2 := φ2.gM2_eq.trans hb_inv.2.2.2.2.2.1
  have hF2_t1 : gT1 F2 = 6 * b.t1 := φ2.gT1_eq.trans hb_inv.2.2.2.2.2.2.1
  have hF2_c4 : gC4 F2 = 8 * b.c4 := φ2.gC4_eq.trans hb_inv.2.2.2.2.2.2.2
  -- Step 4: Difference equations from coeff (n - 3) and coeff (n - 4)
  have hdE : b.e - a.e = 0 := by linarith
  have hdS2 : b.s2 - a.s2 = 0 := by linarith
  have hp3_1 := gP_compl_3 F1 (by omega : 1 ≤ n); rw [hF1c] at hp3_1
  have hp3_2 := gP_compl_3 F2 (by omega : 1 ≤ n); rw [hF2c, hgP1_F, hgP2_F] at hp3_2
  have hk3_1 := gK3_compl F1 (by omega : 2 ≤ n); rw [hF1c] at hk3_1
  have hk3_2 := gK3_compl F2 (by omega : 2 ≤ n); rw [hF2c, hgP1_F, hgP2_F] at hk3_2
  have dp3 : gP H 3 - gP G 3 = - (b.s3 - a.s3) := by linarith
  have dk3 : gK3 H - gK3 G = - 6 * (b.k3 - a.k3) := by linarith
  have hc3 : 6 * (hookPoly H j).coeff (n - 3) = 6 * (hookPoly G j).coeff (n - 3) :=
    congrArg (fun p => 6 * p.coeff (n - 3)) hpoly
  rw [hookPoly_coeff_n_sub_3 (by omega), hookPoly_coeff_n_sub_3 (by omega), hgP1_GH, hgP2_GH] at hc3
  have hdiff3 : chi0 n j * (b.s3 - a.s3) = 6 * chi3 n j * (b.k3 - a.k3) := by
    have h2 : 2 * (chi0 n j * (b.s3 - a.s3)) = 2 * (6 * chi3 n j * (b.k3 - a.k3)) := by
      linear_combination hc3 + 2 * chi0 n j * dp3 - 2 * chi3 n j * dk3
    linarith
  have hp4_1 := gP_compl_4 F1 (by omega : 1 ≤ n); rw [hF1c] at hp4_1
  have hp4_2 := gP_compl_4 F2 (by omega : 1 ≤ n); rw [hF2c, hgP1_F, hgP2_F] at hp4_2
  have hm2_1 := gM2_compl F1 (by omega : 1 ≤ n); rw [hF1c] at hm2_1
  have hm2_2 := gM2_compl F2 (by omega : 1 ≤ n); rw [hF2c, hgP1_GH, hgP2_GH, hgP1_F, hgP2_F] at hm2_2
  have ht1_1 := gT1_compl F1 (by omega : 2 ≤ n); rw [hF1c] at ht1_1
  have ht1_2 := gT1_compl F2 (by omega : 2 ≤ n); rw [hF2c, hgP1_F, hgP2_F] at ht1_2
  have hc4_1 := gC4_compl F1 (by omega : 2 ≤ n); rw [hF1c] at hc4_1
  have hc4_2 := gC4_compl F2 (by omega : 2 ≤ n); rw [hF2c, hgP1_F, hgP2_F] at hc4_2
  have dp4 : gP H 4 - gP G 4 = - 4 * ((n : ℤ) - 1) * (b.s3 - a.s3) + (b.s4 - a.s4) := by
    have h3 : gP F2 3 - gP F1 3 = b.s3 - a.s3 := by rw [hF2_p3, hF1_p3]
    have h4 : gP F2 4 - gP F1 4 = b.s4 - a.s4 := by rw [hF2_p4, hF1_p4]
    linear_combination hp4_2 - hp4_1 - 4 * ((n : ℤ) - 1) * h3 + h4
  have dm2 : gM2 H - gM2 G = - 2 * (b.m2 - a.m2) := by
    rw [hm2_2, hm2_1, hF2_m2, hF1_m2]; ring
  have dt1 : gT1 H - gT1 G = - 18 * ((n : ℤ) - 1) * (b.k3 - a.k3) - 3 * (b.s3 - a.s3) -
      12 * (b.m2 - a.m2) + 6 * (b.t1 - a.t1) := by
    have h3 : gP F2 3 - gP F1 3 = b.s3 - a.s3 := by rw [hF2_p3, hF1_p3]
    have hm2d : gM2 F2 - gM2 F1 = 2 * (b.m2 - a.m2) := by rw [hF2_m2, hF1_m2]; ring
    have ht1d : gT1 F2 - gT1 F1 = 6 * (b.t1 - a.t1) := by rw [hF2_t1, hF1_t1]; ring
    linear_combination ht1_2 - ht1_1 + 3 * ((n : ℤ) - 1) * dk3 - 3 * h3 - 6 * hm2d + ht1d
  have dc4 : gC4 H - gC4 G = 8 * (b.c4 - a.c4) - 8 * (b.m2 - a.m2) + 24 * (b.k3 - a.k3) := by
    have hc4d : gC4 F2 - gC4 F1 = 8 * (b.c4 - a.c4) := by rw [hF2_c4, hF1_c4]; ring
    have hm2d : gM2 F2 - gM2 F1 = 2 * (b.m2 - a.m2) := by rw [hF2_m2, hF1_m2]; ring
    have hk3d : gK3 F2 - gK3 F1 = 6 * (b.k3 - a.k3) := by rw [hF2_k3, hF1_k3]; ring
    linear_combination hc4_2 - hc4_1 + hc4d - 4 * hm2d + 4 * hk3d
  have hc4 : 24 * (hookPoly H j).coeff (n - 4) = 24 * (hookPoly G j).coeff (n - 4) :=
    congrArg (fun p => 24 * p.coeff (n - 4)) hpoly
  rw [hookPoly_coeff_n_sub_4 (by omega), hookPoly_coeff_n_sub_4 (by omega), hgP1_GH, hgP2_GH] at hc4
  set e1 : ℤ := gP G 1
  have hdiff4 :
      chi0 n j * ((24 * ((n : ℤ) - 1) - 8 * e1) * (b.s3 - a.s3) - 6 * (b.s4 - a.s4)) +
      24 * chi2 n j * (- (b.s3 - a.s3) - (b.m2 - a.m2)) -
      24 * chi3 n j * ((6 * ((n : ℤ) - 1) - 2 * e1) * (b.k3 - a.k3) +
        (b.s3 - a.s3) + 4 * (b.m2 - a.m2) - 2 * (b.t1 - a.t1)) +
      24 * chi4 n j * (2 * (b.c4 - a.c4) - 2 * (b.m2 - a.m2) + 6 * (b.k3 - a.k3)) = 0 := by
    linear_combination hc4 - 8 * chi0 n j * e1 * dp3 + 6 * chi0 n j * dp4 -
      24 * chi2 n j * dp3 - 12 * chi2 n j * dm2 + 8 * chi3 n j * e1 * dk3 -
      8 * chi3 n j * dt1 - 6 * chi4 n j * dc4
  -- Step 5: Conclude i1 = i2 and lift ActiveIso F1 F2 to G ≃g H!
  have hi_eq : i1 = i2 := eq_of_diff_eqs (by omega) hj e1 i1 i2 a b ha_eq hb_eq hdE hdS2 hdiff3 hdiff4
  subst hi_eq
  rcases activeIso_to_iso (φ1.trans φ2.symm) with ⟨isoF⟩
  have isoGH : F1ᶜ ≃g F2ᶜ := compl_iso_of_iso isoF
  rw [hF1c, hF2c] at isoGH
  exact ⟨isoGH⟩

end Arxiv260719411Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19411.main :=
  Arxiv260719411Proof.main_proof
