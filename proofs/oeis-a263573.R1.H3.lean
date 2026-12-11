import OMAReductions.R_oeis_a263573_R1

/-!
Proof of `oeis-a263573.R1.H3`: `Nat.nth (fun n => n ∈ S) 12 = 401120980260`.
Credit: @markgoho
-/

open Finset BigOperators OMA.S_oeis_a263573
open scoped Classical

namespace OeisA263573H3

/-! ### Part 1: First 12 primes and primorial values -/

private lemma nth_prime_eq_of_count {i p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by
  rw [← hc]
  exact Nat.nth_count hp

private lemma nth_prime_0 : Nat.nth Nat.Prime 0 = 2 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_1 : Nat.nth Nat.Prime 1 = 3 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_4 : Nat.nth Nat.Prime 4 = 11 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_5 : Nat.nth Nat.Prime 5 = 13 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_6 : Nat.nth Nat.Prime 6 = 17 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_7 : Nat.nth Nat.Prime 7 = 19 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_8 : Nat.nth Nat.Prime 8 = 23 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_9 : Nat.nth Nat.Prime 9 = 29 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_10 : Nat.nth Nat.Prime 10 = 31 :=
  nth_prime_eq_of_count (by decide) (by decide)
private lemma nth_prime_11 : Nat.nth Nat.Prime 11 = 37 :=
  nth_prime_eq_of_count (by decide) (by decide)

private noncomputable def primorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

private def primVal : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 6
  | 3 => 30
  | 4 => 210
  | 5 => 2310
  | 6 => 30030
  | 7 => 510510
  | 8 => 9699690
  | 9 => 223092870
  | 10 => 6469693230
  | 11 => 200560490130
  | 12 => 7420738134810
  | _ => 0

private lemma primorial_succ (k : ℕ) : primorial (k + 1) = primorial k * Nat.nth Nat.Prime k := by
  unfold primorial
  rw [Finset.prod_range_succ]

private lemma primorial_0 : primorial 0 = 1 := by simp [primorial]
private lemma primorial_1 : primorial 1 = 2 := by rw [primorial_succ, primorial_0, nth_prime_0]
private lemma primorial_2 : primorial 2 = 6 := by rw [primorial_succ, primorial_1, nth_prime_1]
private lemma primorial_3 : primorial 3 = 30 := by rw [primorial_succ, primorial_2, nth_prime_2]
private lemma primorial_4 : primorial 4 = 210 := by rw [primorial_succ, primorial_3, nth_prime_3]
private lemma primorial_5 : primorial 5 = 2310 := by rw [primorial_succ, primorial_4, nth_prime_4]
private lemma primorial_6 : primorial 6 = 30030 := by rw [primorial_succ, primorial_5, nth_prime_5]
private lemma primorial_7 : primorial 7 = 510510 := by rw [primorial_succ, primorial_6, nth_prime_6]
private lemma primorial_8 : primorial 8 = 9699690 := by rw [primorial_succ, primorial_7, nth_prime_7]
private lemma primorial_9 : primorial 9 = 223092870 := by rw [primorial_succ, primorial_8, nth_prime_8]
private lemma primorial_10 : primorial 10 = 6469693230 := by rw [primorial_succ, primorial_9, nth_prime_9]
private lemma primorial_11 : primorial 11 = 200560490130 := by rw [primorial_succ, primorial_10, nth_prime_10]
private lemma primorial_12 : primorial 12 = 7420738134810 := by rw [primorial_succ, primorial_11, nth_prime_11]

private lemma primorial_eq_primVal : ∀ k ≤ 12, primorial k = primVal k := by
  intro k hk
  interval_cases k
  · exact primorial_0
  · exact primorial_1
  · exact primorial_2
  · exact primorial_3
  · exact primorial_4
  · exact primorial_5
  · exact primorial_6
  · exact primorial_7
  · exact primorial_8
  · exact primorial_9
  · exact primorial_10
  · exact primorial_11
  · exact primorial_12

private lemma primorial_pos (k : ℕ) : 0 < primorial k := by
  unfold primorial
  refine Finset.prod_pos fun i _ => ?_
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos

private lemma primorial_mono {a b : ℕ} (hab : a ≤ b) : primorial a ≤ primorial b := by
  unfold primorial
  have hsub : Finset.range a ⊆ Finset.range b := Finset.range_mono hab
  rw [← Finset.prod_sdiff hsub]
  have hpos : 1 ≤ ∏ i ∈ Finset.range b \ Finset.range a, Nat.nth Nat.Prime i := by
    refine Finset.one_le_prod' fun i _ => ?_
    exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos
  exact Nat.le_mul_of_pos_left _ hpos

private def prodMask (m : ℕ) : ℕ :=
  (List.range 11).foldl (fun acc i => if m.testBit i then acc * primVal (i + 1) else acc) 1

private noncomputable def maskOf (s : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n + 1 ∈ s then maskOf s n ||| (1 <<< n) else maskOf s n

private lemma maskOf_lt (s : Finset ℕ) : ∀ n, maskOf s n < 2 ^ n := by
  intro n
  induction n with
  | zero => simp [maskOf]
  | succ n ih =>
    simp only [maskOf]
    split_ifs
    · have h1 : (1 <<< n) < 2 ^ (n + 1) := by
        rw [Nat.shiftLeft_eq, one_mul, pow_succ']; omega
      have h2 : maskOf s n < 2 ^ (n + 1) := lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
      exact Nat.or_lt_two_pow h2 h1
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))

private lemma maskOf_testBit (s : Finset ℕ) : ∀ n i, i < n →
    (maskOf s n).testBit i = decide (i + 1 ∈ s) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [maskOf]
    by_cases hin : i = n
    · subst hin
      have hlt : maskOf s i < 2 ^ i := maskOf_lt s i
      have hzero : (maskOf s i).testBit i = false := Nat.testBit_lt_two_pow hlt
      split_ifs with hmem
      · rw [Nat.testBit_or, hzero, Bool.false_or, Nat.testBit_shiftLeft]
        simp [hmem]
      · rw [hzero]
        simp [hmem]
    · have hi' : i < n := by omega
      split_ifs
      · rw [Nat.testBit_or, ih i hi', Nat.testBit_shiftLeft]
        have hge : ¬ (n ≤ i) := by omega
        simp [hge]
      · exact ih i hi'

private lemma prodMask_eq_finset_prod (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 11) :
    ∃ m < 2048, ∏ k ∈ s, primorial k = prodMask m := by
  let m := maskOf s 11
  have hm_lt : m < 2048 := maskOf_lt s 11
  have hm_bit : ∀ i < 11, m.testBit i = decide (i + 1 ∈ s) := maskOf_testBit s 11
  refine ⟨m, hm_lt, ?_⟩
  have hfold : ∀ n ≤ 11,
      (List.range n).foldl (fun acc i => if m.testBit i then acc * primVal (i + 1) else acc) 1 =
      ∏ i ∈ Finset.range n, if i + 1 ∈ s then primVal (i + 1) else 1 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega), Finset.prod_range_succ, hm_bit n (by omega)]
      by_cases hmem : n + 1 ∈ s <;> simp [hmem]
  unfold prodMask
  rw [hfold 11 le_rfl]
  have hprod_eq : ∏ k ∈ s, primorial k = ∏ k ∈ s, primVal k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.mp (hs hk)
    exact primorial_eq_primVal k (by omega)
  rw [hprod_eq, ← Finset.prod_filter]
  refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Icc.mp (hs hk)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rwa [Nat.sub_add_cancel hk'.1]⟩
  · intro a ha b hb hab
    have ha' := (Finset.mem_Icc.mp (hs ha)).1
    have hb' := (Finset.mem_Icc.mp (hs hb)).1
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨i + 1, hi.2, by omega⟩
  · intro k hk
    have hk' := (Finset.mem_Icc.mp (hs hk)).1
    rw [Nat.sub_add_cancel hk']

private lemma exists_mask_of_primorialProd {n : ℕ} (hn : IsPrimorialProd n) (hle : n ≤ 401120980260) :
    ∃ m < 2048, n = prodMask m := by
  rcases hn with ⟨s, h0, rfl⟩
  have hs : s ⊆ Finset.Icc 1 11 := by
    intro k hk
    rw [Finset.mem_Icc]
    have hk1 : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      exact h0 (hk0 ▸ hk)
    refine ⟨hk1, ?_⟩
    by_contra hgt
    have hk12 : 12 ≤ k := by omega
    have hbig : 7420738134810 ≤ primorial k := by
      rw [← primorial_12]
      exact primorial_mono hk12
    have hdvd : primorial k ∣ ∏ j ∈ s, primorial j := Finset.dvd_prod_of_mem primorial hk
    have hprod_pos : 0 < ∏ j ∈ s, primorial j := Finset.prod_pos fun j _ => primorial_pos j
    have hle_prod : primorial k ≤ ∏ j ∈ s, primorial j := Nat.le_of_dvd hprod_pos hdvd
    change ∏ j ∈ s, primorial j ≤ 401120980260 at hle
    omega
  exact prodMask_eq_finset_prod s hs

/-! ### Part 2: Euclid parametrization of `IsArea` and prime-power subset checker -/

private lemma isArea_of_uv {n u v : ℕ} (hv : 0 < v) (hvu : v < u)
    (hcop : Nat.Coprime u v) (hpar : (u + v) % 2 = 1) (heq : u * v * (u ^ 2 - v ^ 2) = n) :
    IsArea n := by
  have hu : 0 < u := by omega
  refine ⟨u ^ 2 - v ^ 2, 2 * u * v, u ^ 2 + v ^ 2, ?_, ?_, ?_, ?_, ?_⟩
  · have : v ^ 2 < u ^ 2 := Nat.pow_lt_pow_left hvu (by norm_num)
    omega
  · positivity
  · have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu.le 2
    zify [hle]
    ring
  · have hcop2 : Nat.Coprime (u ^ 2 - v ^ 2) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]
      have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu.le 2
      have hfac : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by
        zify [hvu.le, hle]; ring
      rw [hfac, Nat.mul_mod, hpar]
      have hsub : (u - v) % 2 = 1 := by omega
      rw [hsub]
    have hcop_u : Nat.Coprime (u ^ 2 - v ^ 2) u := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hd1 : p ∣ u ^ 2 - v ^ 2 := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hd2 : p ∣ u := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hdu2 : p ∣ u ^ 2 := dvd_trans hd2 (dvd_pow_self u (by norm_num))
      have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu.le 2
      have hdv2 : p ∣ v ^ 2 := by
        have hsum : (u ^ 2 - v ^ 2) + v ^ 2 = u ^ 2 := Nat.sub_add_cancel hle
        exact (Nat.dvd_add_right hd1).mp (hsum.symm ▸ hdu2)
      have hdv : p ∣ v := hp.dvd_of_dvd_pow hdv2
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd2 hdv)
    have hcop_v : Nat.Coprime (u ^ 2 - v ^ 2) v := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hd1 : p ∣ u ^ 2 - v ^ 2 := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hd2 : p ∣ v := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hdv2 : p ∣ v ^ 2 := dvd_trans hd2 (dvd_pow_self v (by norm_num))
      have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu.le 2
      have hdu2 : p ∣ u ^ 2 := by
        have hsum : (u ^ 2 - v ^ 2) + v ^ 2 = u ^ 2 := Nat.sub_add_cancel hle
        rw [← hsum]
        exact dvd_add hd1 hdv2
      have hdu : p ∣ u := hp.dvd_of_dvd_pow hdu2
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdu hd2)
    rw [show 2 * u * v = (2 * u) * v by ring]
    exact (hcop2.mul_right hcop_u).mul_right hcop_v
  · rw [← heq]
    ring

private lemma uv_of_isArea {n : ℕ} (hn : IsArea n) :
    ∃ u v : ℕ, 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ (u + v) % 2 = 1 ∧
      u * v * (u ^ 2 - v ^ 2) = n := by
  rcases hn with ⟨a, b, c, ha, hb, hpyth, hcop, harea⟩
  have hc_pos : 0 < c := by nlinarith
  have hpt : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ) := by
    unfold PythagoreanTriple
    have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hpyth
    nlinarith
  have hcopZ : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
    simpa [Int.gcd] using hcop.gcd_eq_one
  have hclass := hpt.isPrimitiveClassified_of_coprime_of_pos hcopZ (by exact_mod_cast hc_pos)
  rcases hclass with ⟨m, k, hmk, hgcd, hpar⟩
  let u := m.natAbs
  let v := k.natAbs
  have hcop_uv : Nat.Coprime u v := hgcd
  have hpar_uv : (u + v) % 2 = 1 := by
    have hm2 : (u : ℤ) % 2 = m % 2 := by
      rcases Int.natAbs_eq m with h | h <;> omega
    have hk2 : (v : ℤ) % 2 = k % 2 := by
      rcases Int.natAbs_eq k with h | h <;> omega
    omega
  have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hmul : (a : ℤ) * (b : ℤ) = 2 * m * k * (m ^ 2 - k ^ 2) := by
    rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; ring
    · rw [h1, h2]
  have h2n : (2 * (n : ℤ)) = 2 * m * k * (m ^ 2 - k ^ 2) := by
    have : (2 * n : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast harea
    linarith
  have hpos_diff : 0 < m ^ 2 - k ^ 2 := by
    rcases hmk with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hpos_mk : 0 < m * k := by
    rcases hmk with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  have hvu : v < u := by
    have hsq : (v : ℤ) ^ 2 < (u : ℤ) ^ 2 := by
      have hm2 : m ^ 2 = (u : ℤ) ^ 2 := (Int.natAbs_sq m).symm
      have hk2 : k ^ 2 = (v : ℤ) ^ 2 := (Int.natAbs_sq k).symm
      linarith
    have hsqN : v ^ 2 < u ^ 2 := by exact_mod_cast hsq
    nlinarith
  have hv_pos : 0 < v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    have hk0 : k = 0 := Int.natAbs_eq_zero.mp hv0
    subst hk0
    simp at hpos_mk
  have hmk_eq : m * k = (u : ℤ) * (v : ℤ) := by
    have habs : (m * k).natAbs = u * v := Int.natAbs_mul m k
    have hnonneg : 0 ≤ m * k := hpos_mk.le
    have := Int.natAbs_of_nonneg hnonneg
    omega
  have heqZ : ((u * v * (u ^ 2 - v ^ 2) : ℕ) : ℤ) = (n : ℤ) := by
    have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu.le 2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
    have hm2 : (u : ℤ) ^ 2 = m ^ 2 := Int.natAbs_sq m
    have hk2 : (v : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
    rw [hm2, hk2, ← hmk_eq]
    linarith
  exact ⟨u, v, hv_pos, hvu, hcop_uv, hpar_uv, by exact_mod_cast heqZ⟩

private lemma u_cube_sub_le {n u v : ℕ} (hv : 0 < v) (hvu : v < u)
    (heq : u * v * (u ^ 2 - v ^ 2) = n) : u * (u ^ 2 - 1) ≤ n := by
  have hle : u ^ 2 - 1 ≤ v * (u ^ 2 - v ^ 2) := by
    have h1 : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu.le 2
    have h2 : 1 ≤ u ^ 2 := by nlinarith
    zify [h1, h2]
    have hdiff : (v : ℤ) * ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) - ((u : ℤ) ^ 2 - 1) =
        ((v : ℤ) - 1) * ((u : ℤ) ^ 2 - ((v : ℤ) ^ 2 + (v : ℤ) + 1)) := by ring
    have hge : (0 : ℤ) ≤ (u : ℤ) ^ 2 - ((v : ℤ) ^ 2 + (v : ℤ) + 1) := by nlinarith
    have hv1 : (0 : ℤ) ≤ (v : ℤ) - 1 := by omega
    nlinarith
  calc
    u * (u ^ 2 - 1) ≤ u * (v * (u ^ 2 - v ^ 2)) := Nat.mul_le_mul_left u hle
    _ = n := by rw [← mul_assoc, heq]

private lemma prime_pow_dvd_three_coprime {p e a b c : ℕ} (hp : p.Prime)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (hdvd : p ^ e ∣ a * b * c) : p ^ e ∣ a ∨ p ^ e ∣ b ∨ p ^ e ∣ c := by
  by_cases hpa : p ∣ a
  · left
    have hpb : ¬ p ∣ b := fun h => hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa h)
    have hpc : ¬ p ∣ c := fun h => hp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hpa h)
    have hcop_bc : Nat.Coprime (p ^ e) (b * c) :=
      ((hp.coprime_iff_not_dvd.mpr hpb).mul_right (hp.coprime_iff_not_dvd.mpr hpc)).pow_left e
    rw [mul_assoc] at hdvd
    exact hcop_bc.dvd_of_dvd_mul_right hdvd
  · by_cases hpb : p ∣ b
    · right; left
      have hpc : ¬ p ∣ c := fun h => hp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hpb h)
      have hcop_ac : Nat.Coprime (p ^ e) (a * c) :=
        ((hp.coprime_iff_not_dvd.mpr hpa).mul_right (hp.coprime_iff_not_dvd.mpr hpc)).pow_left e
      have hdvd' : p ^ e ∣ b * (a * c) := by rwa [show b * (a * c) = a * b * c by ring]
      exact hcop_ac.dvd_of_dvd_mul_right hdvd'
    · right; right
      have hcop_ab : Nat.Coprime (p ^ e) (a * b) :=
        ((hp.coprime_iff_not_dvd.mpr hpa).mul_right (hp.coprime_iff_not_dvd.mpr hpb)).pow_left e
      exact hcop_ab.dvd_of_dvd_mul_left hdvd

private def hasAreaPair (n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], u, v => decide (0 < v ∧ v < u ∧ (u + v) % 2 = 1 ∧ u * v * (u * u - v * v) = n)
  | q :: qs, u, v =>
    (if u * q * (u * q * (u * q) - 1) ≤ n then hasAreaPair n qs (u * q) v else false) ||
    (if v * q * (v * q * (v * q) - 1) ≤ n then hasAreaPair n qs u (v * q) else false) ||
    hasAreaPair n qs u v

private lemma hasAreaPair_sound {n : ℕ} (pps : List ℕ)
    (hpp : ∀ q ∈ pps, ∃ p e, p.Prime ∧ q = p ^ e)
    (u0 v0 u1 v1 w1 : ℕ)
    (hv : 0 < v0 * v1) (hvu : v0 * v1 < u0 * u1)
    (hpar : (u0 * u1 + v0 * v1) % 2 = 1)
    (hab : Nat.Coprime u1 v1) (hac : Nat.Coprime u1 w1) (hbc : Nat.Coprime v1 w1)
    (hprod : u1 * v1 * w1 = pps.prod)
    (heq : (u0 * u1) * (v0 * v1) * ((u0 * u1) ^ 2 - (v0 * v1) ^ 2) = n) :
    hasAreaPair n pps u0 v0 = true := by
  induction pps generalizing u0 v0 u1 v1 w1 with
  | nil =>
    simp only [List.prod_nil] at hprod
    have hu1 : u1 = 1 := (mul_eq_one.mp (mul_eq_one.mp hprod).1).1
    have hv1 : v1 = 1 := (mul_eq_one.mp (mul_eq_one.mp hprod).1).2
    subst hu1; subst hv1
    simp only [mul_one, sq] at hv hvu hpar heq
    simp [hasAreaPair, hv, hvu, hpar, heq]
  | cons q qs ih =>
    simp only [List.prod_cons] at hprod
    obtain ⟨p, e, hp, rfl⟩ := hpp q (List.mem_cons_self ..)
    have hqs : ∀ r ∈ qs, ∃ p' e', p'.Prime ∧ r = p' ^ e' :=
      fun r hr => hpp r (List.mem_cons_of_mem _ hr)
    have hq_dvd : p ^ e ∣ u1 * v1 * w1 := hprod.symm ▸ dvd_mul_right (p ^ e) qs.prod
    have hq_pos : 0 < p ^ e := pow_pos hp.pos e
    have hu_bound : (u0 * u1) * ((u0 * u1) ^ 2 - 1) ≤ n := u_cube_sub_le hv hvu heq
    have hv_bound : (v0 * v1) * ((v0 * v1) ^ 2 - 1) ≤ n := by
      have h1 : (v0 * v1) * ((v0 * v1) ^ 2 - 1) ≤ (u0 * u1) * ((u0 * u1) ^ 2 - 1) := by
        have hsq : (v0 * v1) ^ 2 - 1 ≤ (u0 * u1) ^ 2 - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_left hvu.le 2) 1
        exact Nat.mul_le_mul hvu.le hsq
      exact le_trans h1 hu_bound
    rcases prime_pow_dvd_three_coprime hp hab hac hbc hq_dvd with ⟨u1', rfl⟩ | ⟨v1', rfl⟩ | ⟨w1', rfl⟩
    · have hu1'_pos : 0 < u1' := Nat.pos_of_ne_zero fun h => by subst h; simp at hvu
      have hle_u : u0 * p ^ e ≤ u0 * (p ^ e * u1') := by
        rw [← mul_assoc]
        exact Nat.le_mul_of_pos_right _ hu1'_pos
      have hcond : u0 * p ^ e * (u0 * p ^ e * (u0 * p ^ e) - 1) ≤ n := by
        have h1 : u0 * p ^ e * (u0 * p ^ e * (u0 * p ^ e) - 1) ≤
            (u0 * (p ^ e * u1')) * ((u0 * (p ^ e * u1')) ^ 2 - 1) := by
          rw [sq]
          exact Nat.mul_le_mul hle_u (Nat.sub_le_sub_right (Nat.mul_le_mul hle_u hle_u) 1)
        exact le_trans h1 hu_bound
      have hprod' : u1' * v1 * w1 = qs.prod := by
        have hmul : p ^ e * (u1' * v1 * w1) = p ^ e * qs.prod := by
          rw [← hprod]; ring
        exact Nat.eq_of_mul_eq_mul_left hq_pos hmul
      have hrec := ih hqs (u0 * p ^ e) v0 u1' v1 w1 hv
        (by simpa [mul_assoc] using hvu)
        (by simpa [mul_assoc] using hpar)
        (hab.coprime_dvd_left (dvd_mul_left u1' (p ^ e)))
        (hac.coprime_dvd_left (dvd_mul_left u1' (p ^ e))) hbc hprod'
        (by simpa [mul_assoc] using heq)
      simp only [hasAreaPair, hcond, ↓reduceIte, hrec, Bool.true_or]
    · have hv1'_pos : 0 < v1' := Nat.pos_of_ne_zero fun h => by subst h; simp at hv
      have hle_v : v0 * p ^ e ≤ v0 * (p ^ e * v1') := by
        rw [← mul_assoc]
        exact Nat.le_mul_of_pos_right _ hv1'_pos
      have hcond : v0 * p ^ e * (v0 * p ^ e * (v0 * p ^ e) - 1) ≤ n := by
        have h1 : v0 * p ^ e * (v0 * p ^ e * (v0 * p ^ e) - 1) ≤
            (v0 * (p ^ e * v1')) * ((v0 * (p ^ e * v1')) ^ 2 - 1) := by
          rw [sq]
          exact Nat.mul_le_mul hle_v (Nat.sub_le_sub_right (Nat.mul_le_mul hle_v hle_v) 1)
        exact le_trans h1 hv_bound
      have hprod' : u1 * v1' * w1 = qs.prod := by
        have hmul : p ^ e * (u1 * v1' * w1) = p ^ e * qs.prod := by
          rw [← hprod]; ring
        exact Nat.eq_of_mul_eq_mul_left hq_pos hmul
      have hrec := ih hqs u0 (v0 * p ^ e) u1 v1' w1
        (by simpa [mul_assoc] using hv)
        (by simpa [mul_assoc] using hvu)
        (by simpa [mul_assoc] using hpar)
        (hab.coprime_dvd_right (dvd_mul_left v1' (p ^ e))) hac
        (hbc.coprime_dvd_left (dvd_mul_left v1' (p ^ e))) hprod'
        (by simpa [mul_assoc] using heq)
      simp only [hasAreaPair, hcond, ↓reduceIte, hrec, Bool.or_true, Bool.true_or]
    · have hprod' : u1 * v1 * w1' = qs.prod := by
        have hmul : p ^ e * (u1 * v1 * w1') = p ^ e * qs.prod := by
          rw [← hprod]; ring
        exact Nat.eq_of_mul_eq_mul_left hq_pos hmul
      have hrec := ih hqs u0 v0 u1 v1 w1' hv hvu hpar hab
        (hac.coprime_dvd_right (dvd_mul_left w1' (p ^ e)))
        (hbc.coprime_dvd_right (dvd_mul_left w1' (p ^ e))) hprod' heq
      simp only [hasAreaPair, hrec, Bool.or_true]

private lemma not_isArea_of_hasAreaPair_false {n : ℕ} (pps : List ℕ)
    (hpp : ∀ q ∈ pps, ∃ p e, p.Prime ∧ q = p ^ e)
    (hprod : pps.prod = n) (hchk : hasAreaPair n pps 1 1 = false) : ¬ IsArea n := by
  intro harea
  obtain ⟨u, v, hv, hvu, hcop, hpar, heq⟩ := uv_of_isArea harea
  have hcop_uw : Nat.Coprime u (u ^ 2 - v ^ 2) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hd1 : p ∣ u := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hd2 : p ∣ u ^ 2 - v ^ 2 := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu.le 2
    have hdu2 : p ∣ u ^ 2 := dvd_trans hd1 (dvd_pow_self u (by norm_num))
    have hdv2 : p ∣ v ^ 2 := (Nat.dvd_add_right hd2).mp ((Nat.sub_add_cancel hle).symm ▸ hdu2)
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 (hp.dvd_of_dvd_pow hdv2))
  have hcop_vw : Nat.Coprime v (u ^ 2 - v ^ 2) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hd1 : p ∣ v := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hd2 : p ∣ u ^ 2 - v ^ 2 := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hle : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu.le 2
    have hdv2 : p ∣ v ^ 2 := dvd_trans hd1 (dvd_pow_self v (by norm_num))
    have hdu2 : p ∣ u ^ 2 := by rw [← Nat.sub_add_cancel hle]; exact dvd_add hd2 hdv2
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hdu2) hd1)
  have htrue := hasAreaPair_sound pps hpp 1 1 u v (u ^ 2 - v ^ 2)
    (by simpa using hv) (by simpa using hvu) (by simpa using hpar) hcop hcop_uw hcop_vw
    (heq.trans hprod.symm) (by simpa using heq)
  rw [hchk] at htrue
  exact Bool.false_ne_true htrue

/-! ### Part 3: Prime-power list for `prodMask m` and finite verification -/

private def primes11 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def expOf (m i : ℕ) : ℕ :=
  (List.range 11).countP (fun j => decide (i ≤ j) && m.testBit j)

private def ppList (m : ℕ) : List ℕ :=
  (((List.range 11).map (fun i => (primes11.getD i 1) ^ expOf m i)).filter (fun q => decide (1 < q))).reverse

private lemma ppList_all_prime_pow (m : ℕ) :
    ∀ q ∈ ppList m, ∃ p e, p.Prime ∧ q = p ^ e := by
  intro q hq
  simp only [ppList, List.mem_reverse, List.mem_filter, List.mem_map, List.mem_range,
    decide_eq_true_eq] at hq
  rcases hq with ⟨⟨i, hi, rfl⟩, _⟩
  refine ⟨primes11.getD i 1, expOf m i, ?_, rfl⟩
  interval_cases i <;> decide

private def first12 : List ℕ :=
  [6, 30, 60, 180, 210, 2310, 4620, 60060, 510510, 10810800, 116396280, 200560490130]

private def checkMask (m : ℕ) : Bool :=
  let n := prodMask m
  if n < 401120980260 then
    if first12.contains n then true
    else decide ((ppList m).prod = n) && !hasAreaPair n (ppList m) 1 1
  else true

private def checkAllBits : ℕ → ℕ → Bool
  | 0, m => checkMask m
  | k + 1, m => checkAllBits k (2 * m) && checkAllBits k (2 * m + 1)

private lemma checkAllBits_sound : ∀ k base,
    checkAllBits k base = true → ∀ r < 2 ^ k, checkMask (2 ^ k * base + r) = true := by
  intro k
  induction k with
  | zero =>
    intro base h r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simpa [checkAllBits] using h
  | succ k ih =>
    intro base h r hr
    simp only [checkAllBits, Bool.and_eq_true] at h
    by_cases hlow : r < 2 ^ k
    · have h1 := ih (2 * base) h.1 r hlow
      have heq : 2 ^ (k + 1) * base + r = 2 ^ k * (2 * base) + r := by rw [pow_succ]; ring
      rwa [heq]
    · have hhigh : r - 2 ^ k < 2 ^ k := by rw [pow_succ] at hr; omega
      have h2 := ih (2 * base + 1) h.2 (r - 2 ^ k) hhigh
      have heq : 2 ^ (k + 1) * base + r = 2 ^ k * (2 * base + 1) + (r - 2 ^ k) := by
        have hle : 2 ^ k ≤ r := by omega
        zify [hle]
        ring
      rwa [heq]

private lemma checkAllBits_step {k b : ℕ} (h0 : checkAllBits k (2 * b) = true)
    (h1 : checkAllBits k (2 * b + 1) = true) : checkAllBits (k + 1) b = true := by
  simp [checkAllBits, h0, h1]

private lemma checkAllBits_6_0 : checkAllBits 6 0 = true := by decide
private lemma checkAllBits_6_1 : checkAllBits 6 1 = true := by decide
private lemma checkAllBits_5_4 : checkAllBits 5 4 = true := by decide
private lemma checkAllBits_4_10 : checkAllBits 4 10 = true := by decide
private lemma checkAllBits_4_11 : checkAllBits 4 11 = true := by decide
private lemma checkAllBits_4_12 : checkAllBits 4 12 = true := by decide
private lemma checkAllBits_4_13 : checkAllBits 4 13 = true := by decide
private lemma checkAllBits_4_14 : checkAllBits 4 14 = true := by decide
private lemma checkAllBits_4_15 : checkAllBits 4 15 = true := by decide
private lemma checkAllBits_6_4 : checkAllBits 6 4 = true := by decide
private lemma checkAllBits_6_5 : checkAllBits 6 5 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkAllBits_6_6 : checkAllBits 6 6 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkAllBits_6_7 : checkAllBits 6 7 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkAllBits_7_4 : checkAllBits 7 4 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkAllBits_7_5 : checkAllBits 7 5 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkAllBits_8_3 : checkAllBits 8 3 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkAllBits_8_4 : checkAllBits 8 4 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkAllBits_8_5 : checkAllBits 8 5 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkAllBits_8_6 : checkAllBits 8 6 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkAllBits_8_7 : checkAllBits 8 7 = true := by decide

private lemma checkAllBits_11 : checkAllBits 11 0 = true := by
  have h5_5 : checkAllBits 5 5 = true := checkAllBits_step checkAllBits_4_10 checkAllBits_4_11
  have h5_6 : checkAllBits 5 6 = true := checkAllBits_step checkAllBits_4_12 checkAllBits_4_13
  have h5_7 : checkAllBits 5 7 = true := checkAllBits_step checkAllBits_4_14 checkAllBits_4_15
  have h6_2 : checkAllBits 6 2 = true := checkAllBits_step checkAllBits_5_4 h5_5
  have h6_3 : checkAllBits 6 3 = true := checkAllBits_step h5_6 h5_7
  have h7_0 : checkAllBits 7 0 = true := checkAllBits_step checkAllBits_6_0 checkAllBits_6_1
  have h7_1 : checkAllBits 7 1 = true := checkAllBits_step h6_2 h6_3
  have h7_2 : checkAllBits 7 2 = true := checkAllBits_step checkAllBits_6_4 checkAllBits_6_5
  have h7_3 : checkAllBits 7 3 = true := checkAllBits_step checkAllBits_6_6 checkAllBits_6_7
  have h8_0 : checkAllBits 8 0 = true := checkAllBits_step h7_0 h7_1
  have h8_1 : checkAllBits 8 1 = true := checkAllBits_step h7_2 h7_3
  have h8_2 : checkAllBits 8 2 = true := checkAllBits_step checkAllBits_7_4 checkAllBits_7_5
  have h9_0 : checkAllBits 9 0 = true := checkAllBits_step h8_0 h8_1
  have h9_1 : checkAllBits 9 1 = true := checkAllBits_step h8_2 checkAllBits_8_3
  have h9_2 : checkAllBits 9 2 = true := checkAllBits_step checkAllBits_8_4 checkAllBits_8_5
  have h9_3 : checkAllBits 9 3 = true := checkAllBits_step checkAllBits_8_6 checkAllBits_8_7
  have h10_0 : checkAllBits 10 0 = true := checkAllBits_step h9_0 h9_1
  have h10_1 : checkAllBits 10 1 = true := checkAllBits_step h9_2 h9_3
  exact checkAllBits_step h10_0 h10_1

private lemma checkMask_of_lt {m : ℕ} (hm : m < 2048) : checkMask m = true := by
  have h := checkAllBits_sound 11 0 checkAllBits_11 m hm
  simpa using h

private lemma mem_first12_of_mem_S_lt {n : ℕ} (hnS : n ∈ S) (hlt : n < 401120980260) :
    n ∈ first12 := by
  obtain ⟨m, hm, rfl⟩ := exists_mask_of_primorialProd hnS.2 (le_of_lt hlt)
  have hchk : checkMask m = true := checkMask_of_lt hm
  unfold checkMask at hchk
  simp only [hlt, ↓reduceIte] at hchk
  by_cases hmem : first12.contains (prodMask m) = true
  · exact List.contains_iff_mem.mp hmem
  · simp only [hmem, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hchk
    exfalso
    exact not_isArea_of_hasAreaPair_false (ppList m) (ppList_all_prime_pow m) hchk.1 hchk.2 hnS.1

private lemma isPrimorialProd_of_mask {m : ℕ} (_hm : m < 2048) :
    IsPrimorialProd (prodMask m) := by
  let s : Finset ℕ := ((Finset.range 11).filter (fun i => m.testBit i)).image (· + 1)
  refine ⟨s, ?_, ?_⟩
  · simp [s]
  · have hfold : ∀ n ≤ 11,
        (List.range n).foldl (fun acc i => if m.testBit i then acc * primVal (i + 1) else acc) 1 =
        ∏ i ∈ (Finset.range n).filter (fun i => m.testBit i), primVal (i + 1) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), Finset.range_add_one, Finset.filter_insert]
        by_cases hb : m.testBit n = true
        · rw [if_pos hb, if_pos hb, Finset.prod_insert (by simp), mul_comm]
        · rw [if_neg hb, if_neg hb]
    unfold prodMask
    rw [hfold 11 le_rfl]
    symm
    rw [Finset.prod_image (fun a _ b _ h => by omega)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact primorial_eq_primVal (i + 1) (by omega)

private lemma mem_S_of_witness (n m u v : ℕ) (hm : m < 2048) (hpm : prodMask m = n)
    (hv : 0 < v) (hvu : v < u) (hcop : Nat.Coprime u v) (hpar : (u + v) % 2 = 1)
    (heq : u * v * (u ^ 2 - v ^ 2) = n) : n ∈ S :=
  ⟨isArea_of_uv hv hvu hcop hpar heq, hpm ▸ isPrimorialProd_of_mask hm⟩

private lemma mem_S_6 : 6 ∈ S :=
  mem_S_of_witness 6 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_30 : 30 ∈ S :=
  mem_S_of_witness 30 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_60 : 60 ∈ S :=
  mem_S_of_witness 60 5 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_180 : 180 ∈ S :=
  mem_S_of_witness 180 6 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_210 : 210 ∈ S :=
  mem_S_of_witness 210 8 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_2310 : 2310 ∈ S :=
  mem_S_of_witness 2310 16 11 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_4620 : 4620 ∈ S :=
  mem_S_of_witness 4620 17 11 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_60060 : 60060 ∈ S :=
  mem_S_of_witness 60060 33 20 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_510510 : 510510 ∈ S :=
  mem_S_of_witness 510510 64 34 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_10810800 : 10810800 ∈ S :=
  mem_S_of_witness 10810800 39 176 175 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_116396280 : 116396280 ∈ S :=
  mem_S_of_witness 116396280 131 152 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_200560490130 : 200560490130 ∈ S :=
  mem_S_of_witness 200560490130 1024 1131 1054 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma mem_S_401120980260 : 401120980260 ∈ S :=
  mem_S_of_witness 401120980260 1025 2717 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma count_S_401120980260 :
    Nat.count (fun n => n ∈ S) 401120980260 = 12 := by
  rw [Nat.count_eq_card_filter_range]
  have heq : (Finset.range 401120980260).filter (fun n => n ∈ S) = first12.toFinset := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨hlt, hnS⟩
      exact mem_first12_of_mem_S_lt hnS hlt
    · intro hmem
      simp only [first12, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, mem_S_6⟩
      · exact ⟨by norm_num, mem_S_30⟩
      · exact ⟨by norm_num, mem_S_60⟩
      · exact ⟨by norm_num, mem_S_180⟩
      · exact ⟨by norm_num, mem_S_210⟩
      · exact ⟨by norm_num, mem_S_2310⟩
      · exact ⟨by norm_num, mem_S_4620⟩
      · exact ⟨by norm_num, mem_S_60060⟩
      · exact ⟨by norm_num, mem_S_510510⟩
      · exact ⟨by norm_num, mem_S_10810800⟩
      · exact ⟨by norm_num, mem_S_116396280⟩
      · exact ⟨by norm_num, mem_S_200560490130⟩
  rw [heq]
  decide

end OeisA263573H3

theorem OMA.solution : OMA.R_oeis_a263573_R1.H3 := by
  unfold OMA.R_oeis_a263573_R1.H3
  rw [← OeisA263573H3.count_S_401120980260]
  exact Nat.nth_count OeisA263573H3.mem_S_401120980260
