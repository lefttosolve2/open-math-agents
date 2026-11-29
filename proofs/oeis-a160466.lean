import OMAStatements.S_oeis_a160466

/-!
# Proof of Meijer's five factors for row sums of the Eta triangle (OEIS A160466)

We establish the closed form `rows n = -partialCat (n - 1) * R n` for `n ≥ 2`, where
`R n = scale n * (n - 2)! * n! / 2`, by proving a one-step recurrence for `rows`
in which `c` cancels identically. We then show that `(partialCat k).den = 2 ^ catExp k`
via the 2-adic valuation of the Catalan numbers, and verify by induction that
`R n = (partialCat (n - 1)).den * ff n`.
-/

open OMA.S_oeis_a160466

namespace A160466Work

private lemma log2_succ_of_eq {k : ℕ} (hk : 1 ≤ k) (h : k + 1 = 2 ^ Nat.log 2 (k + 1)) :
    Nat.log 2 (k + 1) = Nat.log 2 k + 1 := by
  set L := Nat.log 2 (k + 1)
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlog : Nat.log 2 k = L - 1 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    constructor
    · have h2 : 2 * 2 ^ (L - 1) = 2 ^ L := by
        rw [← pow_succ', Nat.sub_add_cancel hL]
      have hpos : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    · rw [Nat.sub_add_cancel hL]
      omega
  omega

private lemma log2_succ_of_ne {k : ℕ} (hk : 1 ≤ k) (h : k + 1 ≠ 2 ^ Nat.log 2 (k + 1)) :
    Nat.log 2 (k + 1) = Nat.log 2 k := by
  set L := Nat.log 2 (k + 1)
  have hle : 2 ^ L ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt : k + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k + 1)
  symm
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  omega

private lemma q_eq_scale_div (n : ℕ) : q (n + 3) = scale (n + 3) / scale (n + 2) := by
  unfold q scale
  have hsub1 : n + 3 - 3 = n := by omega
  have hsub2 : n + 3 - 1 = n + 2 := by omega
  have hsub3 : n + 3 - 2 = n + 1 := by omega
  have hsub4 : n + 2 - 1 = n + 1 := by omega
  rw [hsub1, hsub2, hsub3, hsub4]
  by_cases h : n + 2 = 2 ^ Nat.log 2 (n + 2)
  · have hlog : Nat.log 2 (n + 2) = Nat.log 2 (n + 1) + 1 :=
      log2_succ_of_eq (by omega) h
    have hL : 1 ≤ Nat.log 2 (n + 2) := by omega
    have heven : Even n := by
      have hdvd : 2 ∣ n + 2 := by
        rw [h]
        exact dvd_pow_self 2 (by omega)
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t - 1, ?_⟩
      omega
    rw [heven.neg_one_pow, hlog]
    push_cast
    rw [pow_succ]
    have hne : (2 : ℚ) ^ Nat.log 2 (n + 1) ≠ 0 := by positivity
    field_simp
    ring
  · have hlog : Nat.log 2 (n + 2) = Nat.log 2 (n + 1) :=
      log2_succ_of_ne (by omega) h
    rw [hlog]
    have hne : (2 : ℚ) ^ Nat.log 2 (n + 1) ≠ 0 := by positivity
    field_simp
    ring

private lemma log2_two_mul {j : ℕ} (hj : 1 ≤ j) : Nat.log 2 (2 * j) = Nat.log 2 j + 1 := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  have h1 : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 (by omega)
  have h2 : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  constructor
  · rw [pow_succ']
    omega
  · rw [pow_succ']
    omega

private lemma q_odd {j : ℕ} (hj : 1 ≤ j) : q (2 * j + 1) = 2 / (a043529 (j - 1) : ℚ) := by
  unfold q a043529
  have h1 : 2 * j + 1 - 3 = 2 * (j - 1) := by omega
  have h2 : 2 * j + 1 - 1 = 2 * j := by omega
  have h3 : 2 * j + 1 - 2 = 2 * j - 1 := by omega
  have h4 : j - 1 + 1 = j := by omega
  rw [h1, h2, h3, h4, Even.neg_one_pow ⟨j - 1, by omega⟩]
  have hlog2 : Nat.log 2 (2 * j) = Nat.log 2 j + 1 := log2_two_mul hj
  have hiff : 2 * j = 2 ^ Nat.log 2 (2 * j) ↔ j = 2 ^ Nat.log 2 j := by
    rw [hlog2, pow_succ']
    omega
  by_cases h : j = 2 ^ Nat.log 2 j
  · have h' : 2 * j = 2 ^ Nat.log 2 (2 * j) := hiff.mpr h
    have hstep : Nat.log 2 (2 * j) = Nat.log 2 (2 * j - 1) + 1 := by
      have := log2_succ_of_eq (k := 2 * j - 1) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
      rwa [Nat.sub_add_cancel (by omega)] at this
    rw [if_pos h, hstep]
    push_cast
    ring
  · have h' : 2 * j ≠ 2 ^ Nat.log 2 (2 * j) := fun heq => h (hiff.mp heq)
    have hstep : Nat.log 2 (2 * j) = Nat.log 2 (2 * j - 1) := by
      have := log2_succ_of_ne (k := 2 * j - 1) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
      rwa [Nat.sub_add_cancel (by omega)] at this
    rw [if_neg h, hstep]
    norm_num

private lemma q_even {j : ℕ} (hj : 2 ≤ j) : q (2 * j) = 1 := by
  unfold q
  have h1 : 2 * j - 1 ≠ 2 ^ Nat.log 2 (2 * j - 1) := by
    intro heq
    have hL : 1 ≤ Nat.log 2 (2 * j - 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hdvd : 2 ∣ 2 * j - 1 := by
      rw [heq]
      exact dvd_pow_self 2 (by omega)
    omega
  have hstep : Nat.log 2 (2 * j - 1) = Nat.log 2 (2 * j - 2) := by
    have := log2_succ_of_ne (k := 2 * j - 2) (by omega) (by
      have hsub : 2 * j - 2 + 1 = 2 * j - 1 := by omega
      rwa [hsub])
    have hsub : 2 * j - 2 + 1 = 2 * j - 1 := by omega
    rwa [hsub] at this
  rw [hstep]
  ring

private lemma eta_eq_zero_of_le (n : ℕ) (hn : 2 ≤ n) : ∀ m, n ≤ m → eta n m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    intro m hm
    simp only [eta]
    rw [if_neg (by omega)]
  | succ k ih =>
    intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    have hrec : eta (2 + (k + 1)) (r + 2) =
        q (k + 3) * (-eta (k + 2) (r + 1) + ((k : ℚ) + 2) ^ 2 * eta (k + 2) (r + 2)) := by
      have : 2 + (k + 1) = k + 3 := by omega
      rw [this]
      rfl
    rw [hrec]
    have h1 : eta (k + 2) (r + 1) = 0 := by
      rw [show k + 2 = 2 + k by omega]
      exact ih (r + 1) (by omega)
    have h2 : eta (k + 2) (r + 2) = 0 := by
      rw [show k + 2 = 2 + k by omega]
      exact ih (r + 2) (by omega)
    rw [h1, h2]
    ring

private lemma eta_one (n : ℕ) : eta (n + 2) 1 = p (n + 2) * c (n + 2) := by
  cases n with
  | zero =>
    unfold eta p scale c
    norm_num
  | succ n =>
    rfl

private lemma p_succ (n : ℕ) :
    p (n + 3) = q (n + 3) * p (n + 2) * ((2 * (n : ℚ) + 5) * (2 * (n : ℚ) + 4) / 4) := by
  rw [q_eq_scale_div]
  unfold p
  have h1 : 2 * (n + 3) - 1 = (2 * n + 4) + 1 := by omega
  have h2 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
  rw [h1, h2, Nat.factorial_succ, show 2 * n + 4 = (2 * n + 3) + 1 by omega, Nat.factorial_succ]
  push_cast
  have hsc : scale (n + 2) ≠ 0 := by
    unfold scale
    positivity
  rw [pow_succ]
  field_simp
  ring

private lemma rows_succ (n : ℕ) :
    rows (n + 3) =
      q (n + 3) * (((n : ℚ) + 2) ^ 2 - 1) * rows (n + 2) -
        (1 / 2 : ℚ) * q (n + 3) * p (n + 2) := by
  unfold rows
  have hr1 : n + 3 - 1 = n + 2 := by omega
  have hr2 : n + 2 - 1 = n + 1 := by omega
  rw [hr1, hr2]
  rw [Finset.sum_range_succ']
  have h0 : eta (n + 3) (0 + 1) = p (n + 3) * c (n + 3) := rfl
  rw [h0]
  have hsum :
      ∑ i ∈ Finset.range (n + 1), eta (n + 3) (i + 1 + 1) =
        q (n + 3) *
          (-(∑ i ∈ Finset.range (n + 1), eta (n + 2) (i + 1)) +
            ((n : ℚ) + 2) ^ 2 * ∑ i ∈ Finset.range (n + 1), eta (n + 2) (i + 2)) := by
    have hterm :
        ∀ i, eta (n + 3) (i + 1 + 1) =
          q (n + 3) * (-eta (n + 2) (i + 1) + ((n : ℚ) + 2) ^ 2 * eta (n + 2) (i + 2)) :=
      fun _ => rfl
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  rw [hsum]
  have hshift :
      ∑ i ∈ Finset.range (n + 1), eta (n + 2) (i + 2) =
        (∑ i ∈ Finset.range (n + 1), eta (n + 2) (i + 1)) - eta (n + 2) 1 := by
    have h1 := Finset.sum_range_succ (fun i => eta (n + 2) (i + 2)) n
    have h2 := Finset.sum_range_succ' (fun i => eta (n + 2) (i + 1)) n
    have hz : eta (n + 2) (n + 2) = 0 := eta_eq_zero_of_le (n + 2) (by omega) (n + 2) le_rfl
    rw [h1, hz, add_zero, h2]
    ring
  rw [hshift, eta_one n]
  have hcancel :
      p (n + 3) * c (n + 3) - q (n + 3) * ((n : ℚ) + 2) ^ 2 * (p (n + 2) * c (n + 2)) =
        -(1 / 2 : ℚ) * q (n + 3) * p (n + 2) := by
    rw [p_succ n]
    have hc :
        c (n + 3) =
          (2 * (n : ℚ) + 4) * c (n + 2) / (2 * (n : ℚ) + 5) -
            1 / (((n : ℚ) + 2) * (2 * (n : ℚ) + 5)) := rfl
    rw [hc]
    have hne1 : (2 * (n : ℚ) + 5) ≠ 0 := by positivity
    have hne2 : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  linarith

private def R (n : ℕ) : ℚ :=
  scale n * ((n - 2).factorial : ℚ) * (n.factorial : ℚ) / 2

private lemma R_succ (n : ℕ) :
    R (n + 3) = q (n + 3) * (((n : ℚ) + 2) ^ 2 - 1) * R (n + 2) := by
  rw [q_eq_scale_div]
  unfold R
  have h1 : n + 3 - 2 = n + 1 := by omega
  have h2 : n + 2 - 2 = n := by omega
  rw [h1, h2, Nat.factorial_succ n, Nat.factorial_succ (n + 2)]
  push_cast
  have hsc : scale (n + 2) ≠ 0 := by
    unfold scale
    positivity
  field_simp
  ring

private lemma catalan_eq_factorial (k : ℕ) :
    (catalan k : ℚ) = ((2 * k).factorial : ℚ) / ((k.factorial : ℚ) * ((k + 1).factorial : ℚ)) := by
  have h1 : catalan k * (k + 1) = Nat.centralBinom k := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.div_mul_cancel (Nat.succ_dvd_centralBinom k)
  have h2 : Nat.centralBinom k * k.factorial * k.factorial = (2 * k).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at this
    exact this
  have h3 : catalan k * k.factorial * (k + 1).factorial = (2 * k).factorial := by
    calc catalan k * k.factorial * (k + 1).factorial
        = catalan k * (k + 1) * k.factorial * k.factorial := by
          rw [Nat.factorial_succ]; ring
      _ = Nat.centralBinom k * k.factorial * k.factorial := by rw [h1]
      _ = (2 * k).factorial := h2
  have h3q : (catalan k : ℚ) * (k.factorial : ℚ) * ((k + 1).factorial : ℚ) =
      ((2 * k).factorial : ℚ) := by exact_mod_cast h3
  have hf1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2 : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  rw [eq_div_iff (mul_ne_zero hf1 hf2)]
  linarith

private lemma cat_mul_R (n : ℕ) :
    (catalan (n + 2) : ℚ) / 4 ^ (n + 1) * R (n + 3) =
      (1 / 2 : ℚ) * q (n + 3) * p (n + 2) := by
  rw [catalan_eq_factorial (n + 2), q_eq_scale_div]
  unfold R p
  have h1 : n + 3 - 2 = n + 1 := by omega
  have h2 : 2 * (n + 2) = (2 * n + 3) + 1 := by omega
  have h3 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
  rw [h1, h3, h2, Nat.factorial_succ (2 * n + 3), Nat.factorial_succ (n + 1)]
  push_cast
  have hf1 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((n + 3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsc : scale (n + 2) ≠ 0 := by unfold scale; positivity
  have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  rw [pow_succ (4 : ℚ) (n + 1)]
  field_simp
  ring

private lemma rows_eq (n : ℕ) (hn : 2 ≤ n) : rows n = -partialCat (n - 1) * R n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    unfold rows eta partialCat R scale
    norm_num [catalan]
  | succ k ih =>
    have hadd : 2 + (k + 1) = k + 3 := by omega
    have hadd' : 2 + k = k + 2 := by omega
    rw [hadd]
    rw [hadd'] at ih
    rw [rows_succ k, ih, show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
    have hpc : partialCat (k + 2) = partialCat (k + 1) + (catalan (k + 2) : ℚ) / 4 ^ (k + 1) := by
      unfold partialCat
      rw [Finset.sum_range_succ, show k + 1 + 1 = k + 2 by omega]
    rw [hpc, ← cat_mul_R k, R_succ k]
    ring

private lemma catalan_pos (k : ℕ) : 0 < catalan k := by
  rw [catalan_eq_centralBinom_div]
  have hdvd := Nat.succ_dvd_centralBinom k
  have hpos : 0 < Nat.centralBinom k := Nat.centralBinom_pos k
  exact Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.succ_pos k)

private lemma catalan_succ_mul (k : ℕ) :
    catalan (k + 1) * (k + 2) = 2 * (2 * k + 1) * catalan k := by
  have hq : ((catalan (k + 1) * (k + 2) : ℕ) : ℚ) = ((2 * (2 * k + 1) * catalan k : ℕ) : ℚ) := by
    push_cast
    rw [catalan_eq_factorial (k + 1), catalan_eq_factorial k]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ (2 * k + 1),
      Nat.factorial_succ (2 * k), Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast
    have hf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  exact Nat.cast_injective hq

private def catExp (k : ℕ) : ℕ := 2 * (k - 1) - (catalan k).factorization 2

private lemma v2_catalan_succ (k : ℕ) :
    (catalan (k + 1)).factorization 2 + (k + 2).factorization 2 =
      1 + (catalan k).factorization 2 := by
  have h := congrArg (fun m => m.factorization 2) (catalan_succ_mul k)
  have hc1 : catalan (k + 1) ≠ 0 := (catalan_pos _).ne'
  have hc0 : catalan k ≠ 0 := (catalan_pos _).ne'
  rw [Nat.factorization_mul hc1 (by omega), Nat.factorization_mul (by omega) hc0,
    Nat.factorization_mul (by omega) (by omega)] at h
  simp only [Finsupp.add_apply] at h
  have h2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  have hodd : (2 * k + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  rw [h2, hodd] at h
  omega

private lemma v2_catalan_le (k : ℕ) (hk : 1 ≤ k) :
    (catalan k).factorization 2 ≤ 2 * (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h := v2_catalan_succ (1 + m)
    have : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [this]
    omega

private lemma catExp_succ (k : ℕ) (hk : 1 ≤ k) :
    catExp (k + 1) = catExp k + 1 + (k + 2).factorization 2 := by
  unfold catExp
  have h1 := v2_catalan_succ k
  have h2 := v2_catalan_le k hk
  have h3 := v2_catalan_le (k + 1) (by omega)
  omega

private lemma partialCat_eq_odd_div (k : ℕ) (hk : 1 ≤ k) :
    ∃ a : ℕ, Odd a ∧ partialCat k = (a : ℚ) / 2 ^ catExp k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    refine ⟨1, odd_one, ?_⟩
    unfold partialCat catExp
    norm_num [catalan]
  | succ m ih =>
    rcases ih with ⟨a, ha, hpc⟩
    have hm1 : 1 + (m + 1) = (m + 1) + 1 := by omega
    have hm0 : 1 + m = m + 1 := by omega
    rw [hm0] at hpc
    rw [hm1]
    set c := catalan (m + 2)
    set v := c.factorization 2
    set b := c / 2 ^ v
    have hdvd : 2 ^ v ∣ c := Nat.ordProj_dvd c 2
    have hc_eq : 2 ^ v * b = c := Nat.mul_div_cancel' hdvd
    have hb_odd : Odd b := by
      rw [Nat.odd_iff]
      by_contra h
      have h2b : 2 ∣ b := by omega
      have h2v1 : 2 ^ (v + 1) ∣ c := by
        rw [← hc_eq, pow_succ]
        exact mul_dvd_mul_left (2 ^ v) h2b
      have hle : v + 1 ≤ c.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (catalan_pos _).ne').mp h2v1
      omega
    have hvle : v ≤ 2 * (m + 1) := by
      simpa [c, v] using v2_catalan_le (m + 2) (by omega)
    have hce : catExp (m + 2) = 2 * (m + 1) - v := by
      simp [catExp, c, v]
    have hterm : (c : ℚ) / 4 ^ (m + 1) = (b : ℚ) / 2 ^ catExp (m + 2) := by
      have h4 : (4 : ℚ) ^ (m + 1) = (2 : ℚ) ^ v * (2 : ℚ) ^ catExp (m + 2) := by
        rw [← pow_add, hce, Nat.add_sub_of_le hvle, pow_mul]
        norm_num
      have hcq : (c : ℚ) = (2 : ℚ) ^ v * (b : ℚ) := by exact_mod_cast hc_eq.symm
      rw [hcq, h4]
      have hne1 : (2 : ℚ) ^ v ≠ 0 := by positivity
      have hne2 : (2 : ℚ) ^ catExp (m + 2) ≠ 0 := by positivity
      field_simp
    have hstep : catExp (m + 2) = catExp (m + 1) + (1 + (m + 3).factorization 2) := by
      have := catExp_succ (m + 1) (by omega)
      rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega] at this
      omega
    set d := 1 + (m + 3).factorization 2
    refine ⟨a * 2 ^ d + b, ?_, ?_⟩
    · have hev : Even (a * 2 ^ d) := by
        have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
        rcases h2d with ⟨t, ht⟩
        exact ⟨a * t, by rw [ht]; ring⟩
      exact hev.add_odd hb_odd
    · unfold partialCat
      rw [Finset.sum_range_succ]
      change partialCat (m + 1) + (c : ℚ) / 4 ^ (m + 1) =
        ((a * 2 ^ d + b : ℕ) : ℚ) / 2 ^ catExp (m + 2)
      rw [hpc, hterm, hstep, pow_add]
      push_cast
      have hne1 : (2 : ℚ) ^ catExp (m + 1) ≠ 0 := by positivity
      have hne2 : (2 : ℚ) ^ d ≠ 0 := by positivity
      field_simp

private lemma rat_den_of_coprime {a b : ℕ} (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).den = b := by
  set x : ℚ := (a : ℚ) / (b : ℚ)
  have hxq : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
    have h1 : (x.num : ℚ) / (x.den : ℚ) = (a : ℚ) / (b : ℚ) := x.num_div_den
    have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    field_simp at h1
    linarith
  have hxz : x.num * (b : ℤ) = (a : ℤ) * (x.den : ℤ) := by exact_mod_cast hxq
  have hxnat : x.num.natAbs * b = a * x.den := by
    have h := congrArg Int.natAbs hxz
    simpa [Int.natAbs_mul] using h
  have hdvd1 : b ∣ x.den := by
    apply hcop.symm.dvd_of_dvd_mul_left
    exact ⟨x.num.natAbs, by linarith⟩
  have hdvd2 : x.den ∣ b := by
    apply x.reduced.symm.dvd_of_dvd_mul_left
    exact ⟨a, by linarith⟩
  exact Nat.dvd_antisymm hdvd2 hdvd1

private lemma partialCat_den (k : ℕ) (hk : 1 ≤ k) :
    (partialCat k).den = 2 ^ catExp k := by
  rcases partialCat_eq_odd_div k hk with ⟨a, ha, hpc⟩
  rw [hpc]
  have hcop : Nat.Coprime a (2 ^ catExp k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    rcases ha with ⟨t, rfl⟩
    omega
  simpa using rat_den_of_coprime (by positivity) hcop

private lemma a045896_eq {j : ℕ} (hj : 2 ≤ j) :
    a045896 (j - 2) = if Even j then (j - 1) * j / 2 else (j - 1) * j := by
  unfold a045896
  have hj1 : ((j - 2 : ℕ) : ℚ) + 1 = ((j - 1 : ℕ) : ℚ) := by
    have : j - 2 + 1 = j - 1 := by omega
    exact_mod_cast this
  have hj2 : ((j - 2 : ℕ) : ℚ) + 2 = (j : ℚ) := by
    have : j - 2 + 2 = j := by omega
    exact_mod_cast this
  rw [hj1, hj2]
  by_cases hev : Even j
  · rw [if_pos hev]
    rcases hev with ⟨t, rfl⟩
    have ht : 1 ≤ t := by omega
    have hdiv : ((t + t - 2 : ℕ) : ℚ) / (((t + t - 1 : ℕ) : ℚ) * ((t + t : ℕ) : ℚ)) =
        ((t - 1 : ℕ) : ℚ) / ((((t + t - 1) * t : ℕ) : ℚ)) := by
      have h1 : ((t + t - 2 : ℕ) : ℚ) = 2 * ((t - 1 : ℕ) : ℚ) := by
        have : t + t - 2 = 2 * (t - 1) := by omega
        exact_mod_cast this
      have h2 : ((t + t : ℕ) : ℚ) = 2 * (t : ℚ) := by
        have : t + t = 2 * t := by omega
        exact_mod_cast this
      rw [h1, h2]
      push_cast
      have hne1 : ((t + t - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [hdiv]
    have hcop : Nat.Coprime (t - 1) ((t + t - 1) * t) := by
      apply Nat.Coprime.mul_right
      · rw [show t + t - 1 = 1 + 2 * (t - 1) by omega, Nat.coprime_iff_gcd_eq_one,
          Nat.gcd_comm, Nat.gcd_add_mul_right_left, Nat.gcd_one_left]
      · rw [show t = (t - 1) + 1 by omega]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rw [rat_den_of_coprime (mul_ne_zero (by omega) (by omega)) hcop]
    rw [show (t + t - 1) * (t + t) = (t + t - 1) * t * 2 by ring,
      Nat.mul_div_cancel _ (by norm_num)]
  · rw [if_neg hev]
    have hmul : (((j - 1 : ℕ) : ℚ) * (j : ℚ)) = (((j - 1) * j : ℕ) : ℚ) := by push_cast; rfl
    rw [hmul]
    have hcop : Nat.Coprime (j - 2) ((j - 1) * j) := by
      apply Nat.Coprime.mul_right
      · rw [show j - 1 = (j - 2) + 1 by omega]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      · rw [show j = (j - 2) + 2 by omega]
        apply Nat.coprime_self_add_right.mpr
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
        intro h2
        apply hev
        rcases h2 with ⟨t, ht⟩
        exact ⟨t + 1, by omega⟩
    exact rat_den_of_coprime (mul_ne_zero (by omega) (by omega)) hcop

private lemma step_identity (n : ℕ) :
    q (n + 3) * (((n : ℚ) + 2) ^ 2 - 1) =
      (2 : ℚ) ^ (1 + (n + 3).factorization 2) * sf (n + 3) := by
  unfold sf
  by_cases hpar : (n + 3) % 2 = 0
  · rw [if_pos hpar]
    set j := (n + 3) / 2
    have hj_eq : n + 3 = 2 * j := by omega
    have hj2 : 2 ≤ j := by omega
    rw [hj_eq, q_even hj2]
    have hfac : (2 * j).factorization 2 = 1 + j.factorization 2 := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
    rw [hfac, show ((n : ℚ) + 2) = 2 * (j : ℚ) - 1 by
      have : n + 2 = 2 * j - 1 := by omega
      have hcast : ((n + 2 : ℕ) : ℚ) + 1 = (2 * j : ℚ) := by exact_mod_cast (show n + 2 + 1 = 2 * j by omega)
      push_cast at hcast
      linarith]
    rw [a045896_eq hj2]
    unfold a160467
    by_cases hevj : Even j
    · rw [if_pos hevj]
      have hv : 1 ≤ j.factorization 2 := by
        rcases hevj with ⟨t, ht⟩
        have h2 : 2 ∣ j := ⟨t, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2
      have hpow : (2 : ℚ) ^ (1 + (1 + j.factorization 2)) /
          ((2 ^ (j.factorization 2 - 1) : ℕ) : ℚ) = 8 := by
        push_cast
        rw [show 1 + (1 + j.factorization 2) = (j.factorization 2 - 1) + 3 by omega, pow_add]
        have hne : (2 : ℚ) ^ (j.factorization 2 - 1) ≠ 0 := by positivity
        field_simp
        norm_num
      have hhalf : (((j - 1) * j / 2 : ℕ) : ℚ) * 2 = ((j - 1 : ℕ) : ℚ) * (j : ℚ) := by
        rcases hevj with ⟨t, ht⟩
        have : (j - 1) * j / 2 * 2 = (j - 1) * j := by
          have hdvd : 2 ∣ (j - 1) * j := dvd_mul_of_dvd_right ⟨t, by omega⟩ _
          exact Nat.div_mul_cancel hdvd
        exact_mod_cast this
      have hj1 : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by
        have : j - 1 + 1 = j := by omega
        have hcast : ((j - 1 : ℕ) : ℚ) + 1 = (j : ℚ) := by exact_mod_cast this
        linarith
      rw [hj1] at hhalf
      have hne : ((2 ^ (j.factorization 2 - 1) : ℕ) : ℚ) ≠ 0 := by positivity
      calc 1 * ((2 * (j : ℚ) - 1) ^ 2 - 1)
          = 4 * (((j : ℚ) - 1) * (j : ℚ)) := by ring
        _ = 4 * ((((j - 1) * j / 2 : ℕ) : ℚ) * 2) := by rw [hhalf]
        _ = 8 * (((j - 1) * j / 2 : ℕ) : ℚ) := by ring
        _ = (2 : ℚ) ^ (1 + (1 + j.factorization 2)) /
              ((2 ^ (j.factorization 2 - 1) : ℕ) : ℚ) * (((j - 1) * j / 2 : ℕ) : ℚ) := by
            rw [hpow]
        _ = (2 : ℚ) ^ (1 + (1 + j.factorization 2)) *
              ((((j - 1) * j / 2 : ℕ) : ℚ) / ((2 ^ (j.factorization 2 - 1) : ℕ) : ℚ)) := by
            ring
    · rw [if_neg hevj]
      have hv0 : j.factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h2
        apply hevj
        rcases h2 with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      rw [hv0]
      have hj1 : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by
        have hcast : ((j - 1 : ℕ) : ℚ) + 1 = (j : ℚ) := by exact_mod_cast (show j - 1 + 1 = j by omega)
        linarith
      push_cast
      rw [hj1]
      norm_num
      ring
  · rw [if_neg hpar]
    set j := (n + 3) / 2
    have hj_eq : n + 3 = 2 * j + 1 := by omega
    have hj1 : 1 ≤ j := by omega
    rw [hj_eq, q_odd hj1]
    have hfac : (2 * j + 1).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    rw [hfac]
    have hn2 : ((n : ℚ) + 2) = 2 * (j : ℚ) := by
      have hcast : ((n + 2 : ℕ) : ℚ) = (2 * j : ℚ) := by exact_mod_cast (show n + 2 = 2 * j by omega)
      push_cast at hcast
      exact hcast
    rw [hn2]
    unfold a000466
    ring

private lemma R_eq_den_mul_ff (n : ℕ) (hn : 2 ≤ n) :
    R n = ((partialCat (n - 1)).den : ℚ) * ff n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    unfold R scale partialCat ff
    norm_num [catalan]
  | succ k ih =>
    have hadd : 2 + (k + 1) = k + 3 := by omega
    have hadd' : 2 + k = k + 2 := by omega
    rw [hadd]
    rw [hadd'] at ih
    rw [R_succ k, ih, show ff (k + 3) = sf (k + 3) * ff (k + 2) from rfl]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
    rw [partialCat_den (k + 2) (by omega), partialCat_den (k + 1) (by omega)]
    rw [catExp_succ (k + 1) (by omega), show k + 1 + 2 = k + 3 by omega]
    rw [show catExp (k + 1) + 1 + (k + 3).factorization 2 =
      catExp (k + 1) + (1 + (k + 3).factorization 2) by omega]
    rw [pow_add]
    push_cast
    rw [step_identity k]
    ring

theorem root : ∀ n : ℕ, 2 ≤ n → rows n = -(a119951 (n - 1) : ℚ) * ff n := by
  intro n hn
  rw [rows_eq n hn, R_eq_den_mul_ff n hn]
  unfold a119951
  have hden : ((partialCat (n - 1)).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (partialCat (n - 1)).den_nz
  have hrat : partialCat (n - 1) * ((partialCat (n - 1)).den : ℚ) =
      ((partialCat (n - 1)).num : ℚ) := by
    nth_rw 1 [← (partialCat (n - 1)).num_div_den]
    exact div_mul_cancel₀ _ hden
  linear_combination -ff n * hrat

end A160466Work

theorem OMA.solution : type_of% @OMA.S_oeis_a160466.main := A160466Work.root
