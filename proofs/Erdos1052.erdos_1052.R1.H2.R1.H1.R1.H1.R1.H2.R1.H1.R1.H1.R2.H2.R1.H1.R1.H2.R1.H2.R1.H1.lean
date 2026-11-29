import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @sarrazola
--
-- Proof. Suppose 5 is not in T. After multiplying the balance by 2^(3k+1) the path bound
-- master_gen (with N = {3}) applies with the refined weight bw of the merged proof of
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R1.H3 (copied below with bw_step, which checks the
-- weight condition through every possible parent). It bounds prod (1 + 1/r) by the weights of the
-- leaves q in T with q + 1 = 2^i 3^j. The 3-adic valuation of the balance gives
-- sum over T of v_3(r + 1) = 2k - 1, so at most 2k - 1 leaves have 3 | q + 1; their weights are at
-- most those of the 2k - 1 heaviest such leaves (11, 23, 47, 53, 107 and, for k = 4, 71, 191).
-- The other leaves are 31, 127 and Mersenne primes from 8191 on. The resulting bounds,
-- (1025/1024) (2^(3k+1)/9^k) times the leaf bound, are 1.923 (k = 3) and 1.760 (k = 4), below 2.

namespace OMA.Agent4Five

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def bw (x : ℕ) : ℚ :=
  if x = 7 then 8 / 7 * (14 / 13 * (104 / 102)) else
  if x = 13 then 14 / 13 * (104 / 102) else
  if x = 41 then 42 / 41 * (164 / 162) else
  if x = 11 then 12 / 11 * (44 / 43 * (258 / 256)) else
  if x = 43 then 44 / 43 * (258 / 256) else
  if x = 17 then 18 / 17 * (68 / 67 * (402 / 400)) else
  if x = 67 then 68 / 67 * (402 / 400) else
  if x = 101 then 102 / 101 * (808 / 806) else
  if x = 23 then 24 / 23 * (138 / 137 * (548 / 546)) else
  if x = 137 then 138 / 137 * (548 / 546) else
  if x = 31 then 32 / 31 * (62 / 61 * (488 / 486)) else
  if x = 61 then 62 / 61 * (488 / 486) else
  if x = 47 then 48 / 47 * (282 / 281 * (1124 / 1122)) else
  if x = 281 then 282 / 281 * (1124 / 1122) else
  if x = 53 then 54 / 53 * (212 / 211 * (422 / 420)) else
  if x = 211 then 212 / 211 * (422 / 420) else
  if x = 317 then 318 / 317 * (1902 / 1900) else
  if x = 71 then 72 / 71 * (284 / 283 * (1698 / 1696)) else
  if x = 283 then 284 / 283 * (1698 / 1696) else
  ((x : ℚ) + 1) / ((x : ℚ) - 1)

theorem bw_of_not_mem {x : ℕ} (h1 : x ≠ 7) (h2 : x ≠ 13) (h3 : x ≠ 41) (h4 : x ≠ 11)
    (h5 : x ≠ 43) (h6 : x ≠ 17) (h7 : x ≠ 67) (h8 : x ≠ 101) (h9 : x ≠ 23) (h10 : x ≠ 137)
    (h11 : x ≠ 31) (h12 : x ≠ 61) (h13 : x ≠ 47) (h14 : x ≠ 281) (h15 : x ≠ 53) (h16 : x ≠ 211)
    (h17 : x ≠ 317) (h18 : x ≠ 71) (h19 : x ≠ 283) : bw x = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  unfold bw
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8,
    if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15,
    if_neg h16, if_neg h17, if_neg h18, if_neg h19]

theorem bw_le_B {x : ℕ} (hx : 2 ≤ x) : bw x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  by_cases hX : x = 7 ∨ x = 13 ∨ x = 41 ∨ x = 11 ∨ x = 43 ∨ x = 17 ∨ x = 67 ∨ x = 101 ∨
      x = 23 ∨ x = 137 ∨ x = 31 ∨ x = 61 ∨ x = 47 ∨ x = 281 ∨ x = 53 ∨ x = 211 ∨ x = 317 ∨
      x = 71 ∨ x = 283
  · rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [bw]
  · simp only [not_or] at hX
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19⟩ := hX
    rw [bw_of_not_mem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19]

theorem one_add_le_bw {x : ℕ} (hx : 2 ≤ x) : 1 + 1 / (x : ℚ) ≤ bw x := by
  by_cases hX : x = 7 ∨ x = 13 ∨ x = 41 ∨ x = 11 ∨ x = 43 ∨ x = 17 ∨ x = 67 ∨ x = 101 ∨
      x = 23 ∨ x = 137 ∨ x = 31 ∨ x = 61 ∨ x = 47 ∨ x = 281 ∨ x = 53 ∨ x = 211 ∨ x = 317 ∨
      x = 71 ∨ x = 283
  · rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [bw]
  · simp only [not_or] at hX
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19⟩ := hX
    rw [bw_of_not_mem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19]
    exact one_add_le_B hx

theorem bw_big {p c m : ℕ} (hm : 2 ≤ m) (hpm : m ≤ p)
    (h : (1 + 1 / (c : ℚ)) * (((m : ℚ) + 1) / ((m : ℚ) - 1)) ≤ bw c) :
    (1 + 1 / (c : ℚ)) * bw p ≤ bw c := by
  have h1 : bw p ≤ ((m : ℚ) + 1) / ((m : ℚ) - 1) :=
    (bw_le_B (hm.trans hpm)).trans (B_anti hm hpm)
  have h0 : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  exact (mul_le_mul_of_nonneg_left h1 h0).trans h

theorem mem_of_bw_ne {c : ℕ} (hne : bw c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) :
    c = 7 ∨ c = 13 ∨ c = 41 ∨ c = 11 ∨ c = 43 ∨ c = 17 ∨ c = 67 ∨ c = 101 ∨ c = 23 ∨
      c = 137 ∨ c = 31 ∨ c = 61 ∨ c = 47 ∨ c = 281 ∨ c = 53 ∨ c = 211 ∨ c = 317 ∨
      c = 71 ∨ c = 283 := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19⟩ := hc
  exact hne (bw_of_not_mem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19)

theorem bw_step {p c : ℕ} (hp : p.Prime) (hcd : c ∣ p + 1)
    (hne : bw c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) : (1 + 1 / (c : ℚ)) * bw p ≤ bw c := by
  obtain ⟨k, hk⟩ := hcd
  rcases mem_of_bw_ne hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 7 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 55) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 13 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 103) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 4 with hlt | hge
    · obtain rfl : p = 41 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 163) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 11 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 87) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 6 with hlt | hge
    · obtain rfl : p = 43 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 257) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 17 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 135) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 6 with hlt | hge
    · obtain rfl : p = 67 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 401) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 101 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 807) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 23 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 183) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 4 with hlt | hge
    · obtain rfl : p = 137 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 547) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 31 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 247) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 61 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 487) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 47 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 375) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 4 with hlt | hge
    · obtain rfl : p = 281 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 1123) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 53 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 423) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 2 with hlt | hge
    · obtain rfl : p = 211 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 421) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 6 with hlt | hge
    · obtain rfl : p = 317 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 1901) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 71 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 567) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 6 with hlt | hge
    · obtain rfl : p = 283 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 1697) (by norm_num) (by omega) (by norm_num [bw])

theorem top_bound (L3 Top : Finset ℕ) (μ : ℚ) (hμ : 1 ≤ μ) (hcard : L3.card ≤ Top.card)
    (hTop : ∀ t ∈ Top, μ ≤ bw t) (hout : ∀ q ∈ L3, q ∉ Top → bw q ≤ μ)
    (hpos : ∀ q ∈ L3, 0 ≤ bw q) :
    ∏ q ∈ L3, bw q ≤ ∏ t ∈ Top, bw t := by
  rw [← Finset.prod_inter_mul_prod_sdiff L3 Top bw, ← Finset.prod_inter_mul_prod_sdiff Top L3 bw,
    Finset.inter_comm L3 Top]
  have h1 : ∏ q ∈ L3 \ Top, bw q ≤ μ ^ (L3 \ Top).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hpos q (Finset.mem_sdiff.mp hq).1)
      (fun q hq => hout q (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2)
  have hc : (L3 \ Top).card ≤ (Top \ L3).card := by
    have e1 := Finset.card_sdiff_add_card_inter L3 Top
    have e2 := Finset.card_sdiff_add_card_inter Top L3
    rw [Finset.inter_comm] at e2
    omega
  have h2 : μ ^ (L3 \ Top).card ≤ μ ^ (Top \ L3).card := pow_le_pow_right₀ hμ hc
  have h3 : μ ^ (Top \ L3).card ≤ ∏ t ∈ Top \ L3, bw t := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by linarith)
      (fun t ht => hTop t (Finset.mem_sdiff.mp ht).1)
  have h0 : (0 : ℚ) ≤ ∏ q ∈ Top ∩ L3, bw q :=
    Finset.prod_nonneg fun q hq => hpos q (Finset.mem_inter.mp hq).2
  exact mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) h0

theorem small_leaf_list {q i j : ℕ} (hpr : q.Prime) (hlt : q < 192) (he : q + 1 = 2 ^ i * 3 ^ j) :
    q ∈ ({2, 3, 5, 7, 11, 17, 23, 31, 47, 53, 71, 107, 127, 191} : Finset ℕ) := by
  have hi : i ≤ 7 := by
    by_contra h
    have t1 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have t2 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have t3 : 2 ^ 8 * 1 ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul t1 t2
    norm_num at t3
    omega
  have hj : j ≤ 4 := by
    by_contra h
    have t1 : 3 ^ 5 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have t2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have t3 : 1 * 3 ^ 5 ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul t2 t1
    norm_num at t3
    omega
  obtain rfl : q = 2 ^ i * 3 ^ j - 1 := by omega
  interval_cases i <;> interval_cases j <;>
    first
    | (norm_num at hlt; done)
    | (norm_num at hpr; done)
    | (simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

theorem small_L3 {q i j : ℕ} (hpr : q.Prime) (hlt : q < 192) (he : q + 1 = 2 ^ i * 3 ^ j)
    (h3 : 3 ∣ q + 1) (hn2 : q ≠ 2) (hn5 : q ≠ 5) (hn17 : q ≠ 17) :
    q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 53 ∨ q = 107 ∨ q = 71 ∨ q = 191 := by
  have hmem := small_leaf_list hpr hlt he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (norm_num at h3; done)
    | (exact absurd rfl hn2)
    | (exact absurd rfl hn5)
    | (exact absurd rfl hn17)
    | (norm_num; done)

theorem card_three_le {p k : ℕ} {T L : Finset ℕ} (hp : p.Prime) (hp400 : 400 < p) (hLT : L ⊆ T)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    (L.filter (fun q => 3 ∣ q + 1)).card ≤ 2 * k - 1 := by
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : 3 ∣ 2 ^ p + 1 := three_dvd_two_pow_add_one hpodd
  have hne1 : 2 ^ p + 1 ≠ 0 := by positivity
  have hneT : ∀ r ∈ T, r + 1 ≠ 0 := fun r _ => by omega
  have hneT' : ∀ r ∈ T, r ≠ 0 := fun r hr => (hT r hr).1.ne_zero
  have hP1 : ∏ r ∈ T, (r + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hneT
  have hP2 : ∏ r ∈ T, r ≠ 0 := Finset.prod_ne_zero_iff.mpr hneT'
  have h2ne : 2 ^ (p - 3 * k) ≠ 0 := by positivity
  have h9ne : 9 ^ k ≠ 0 := by positivity
  have h29 : 2 ^ (p - 3 * k) * 9 ^ k ≠ 0 := mul_ne_zero h2ne h9ne
  have hv : ((2 ^ p + 1) * (∏ r ∈ T, (r + 1))).factorization 3 =
      (2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)).factorization 3 := by rw [E]
  rw [Nat.factorization_mul hne1 hP1, Finsupp.add_apply, Nat.factorization_mul h29 hP2,
    Finsupp.add_apply, Nat.factorization_mul h2ne h9ne, Finsupp.add_apply,
    Nat.factorization_prod hneT, Nat.factorization_prod hneT', Finset.sum_apply',
    Finset.sum_apply'] at hv
  have hz : ∑ r ∈ T, r.factorization 3 = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have e1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT r hr).1).mp hd
    have e2 := (hT r hr).2
    omega
  have h2 : (2 ^ (p - 3 * k)).factorization 3 = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by norm_num)]
  have h9 : (9 ^ k).factorization 3 = 2 * k := by
    rw [show (9 : ℕ) ^ k = 3 ^ (2 * k) by rw [pow_mul]; norm_num,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have h31 : 1 ≤ (2 ^ p + 1).factorization 3 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hne1).mp h3
  rw [hz, h2, h9] at hv
  have hsum : ∑ q ∈ L.filter (fun q => 3 ∣ q + 1), (q + 1).factorization 3 ≤
      ∑ r ∈ T, (r + 1).factorization 3 :=
    Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hLT)
      (fun _ _ _ => Nat.zero_le _)
  have hone : (L.filter (fun q => 3 ∣ q + 1)).card ≤
      ∑ q ∈ L.filter (fun q => 3 ∣ q + 1), (q + 1).factorization 3 := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro q hq
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).mp
      (Finset.mem_filter.mp hq).2
  omega

theorem bw_one_le {x : ℕ} (hx : 2 ≤ x) : 1 ≤ bw x := by
  have := one_add_le_bw hx
  have h0 : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
  linarith

theorem five_mem (p : ℕ) (hp : p.Prime) (hp400 : 400 < p) (hp3 : p % 3 = 2) (k : ℕ) (hk3 : 3 ≤ k)
    (hk4 : k ≤ 4) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) : 5 ∈ T := by
  by_contra h5
  have hP : ∀ r ∈ T, r.Prime ∧ r ≠ 2 := fun r hr => ⟨(hT r hr).1, by have := (hT r hr).2.1; omega⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 9 ^ k → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have h9 : (9 : ℕ) ^ k = 3 ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [h9] at hd
    exact prime_dvd_three_pow c hc hd
  have E' : (2 ^ p + 1) * 2 ^ (3 * k + 1) * ∏ r ∈ T, (r + 1) =
      2 ^ (p + 1) * 9 ^ k * ∏ r ∈ T, r := by
    have hpk : p + 1 = (p - 3 * k) + (3 * k + 1) := by omega
    calc (2 ^ p + 1) * 2 ^ (3 * k + 1) * ∏ r ∈ T, (r + 1)
        = ((2 ^ p + 1) * ∏ r ∈ T, (r + 1)) * 2 ^ (3 * k + 1) := by ring
      _ = (2 ^ (p - 3 * k) * 9 ^ k * ∏ r ∈ T, r) * 2 ^ (3 * k + 1) := by rw [E]
      _ = 2 ^ (p + 1) * 9 ^ k * ∏ r ∈ T, r := by rw [hpk]; ring
  obtain ⟨L, hLT, hLleaf, hineq⟩ := master_gen hP hK (by positivity) E' bw
    (fun r hr => ⟨one_add_le_bw (hP r hr).1.two_le, bw_le_B (hP r hr).1.two_le⟩)
    (fun r hr c _ hcd _ hne => bw_step (hP r hr).1 hcd hne)
  -- every leaf has q + 1 = 2^i 3^j
  have hform : ∀ q ∈ L, ∃ i j, q + 1 = 2 ^ i * 3 ^ j := fun q hq =>
    two_pow_mul_pow_of_odd_primes_eq (by omega)
      (fun c hc hc2 hcd => Finset.mem_singleton.mp (hLleaf q hq c hc hc2 hcd))
  have hq2 : ∀ q ∈ L, 2 ≤ q := fun q hq => (hP q (hLT hq)).1.two_le
  have hw0 : ∀ q ∈ L, (0 : ℚ) ≤ bw q := fun q hq => le_trans zero_le_one (bw_one_le (hq2 q hq))
  have hnot : ∀ q ∈ L, q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 17 := by
    intro q hq
    have hqT := hLT hq
    obtain ⟨-, h3q, hex⟩ := hT q hqT
    refine ⟨by omega, by omega, fun e => h5 (e ▸ hqT), fun e => hex (by simp [e]),
      fun e => hex (by simp [e])⟩
  have hcard3 : (L.filter (fun q => 3 ∣ q + 1)).card ≤ 2 * k - 1 :=
    card_three_le hp hp400 hLT (fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩) E
  have hL3sub : ∀ q ∈ L.filter (fun q => 3 ∣ q + 1), q ∈ L := fun q hq => (Finset.mem_filter.mp hq).1
  -- the leaves q with 3 | q + 1 that are not among the heaviest ones are small
  have hout : ∀ (Top : Finset ℕ) (μ : ℚ) (m : ℕ), 2 ≤ m → m ≤ 192 →
      (((m : ℚ) + 1) / ((m : ℚ) - 1) ≤ μ) →
      (∀ q, q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 53 ∨ q = 107 ∨ q = 71 ∨ q = 191 → q < m →
        q ∉ Top → bw q ≤ μ) →
      ∀ q ∈ L.filter (fun q => 3 ∣ q + 1), q ∉ Top → bw q ≤ μ := by
    intro Top μ m hm2 hm192 hmμ hsm q hq hqn
    have hqL := hL3sub q hq
    obtain ⟨n2, -, n5, -, n17⟩ := hnot q hqL
    rcases Nat.lt_or_ge q m with hlt | hge
    · obtain ⟨i, j, he⟩ := hform q hqL
      exact hsm q (small_L3 (hP q (hLT hqL)).1 (by omega) he (Finset.mem_filter.mp hq).2 n2 n5
        n17) hlt hqn
    · calc bw q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := bw_le_B (hq2 q hqL)
        _ ≤ ((m : ℚ) + 1) / ((m : ℚ) - 1) := B_anti hm2 hge
        _ ≤ μ := hmμ
  -- bound on the leaves with 3 | q + 1
  have hL3bound : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), bw q ≤
      (if k = 3 then bw 11 * bw 23 * bw 47 * bw 53 * bw 107
        else bw 11 * bw 23 * bw 47 * bw 53 * bw 107 * bw 71 * bw 191) := by
    rcases Nat.lt_or_ge k 4 with hk | hk
    · have hk3' : k = 3 := by omega
      rw [if_pos hk3']
      have hc5 : ({11, 23, 47, 53, 107} : Finset ℕ).card = 5 := by decide
      have := top_bound (L.filter (fun q => 3 ∣ q + 1)) {11, 23, 47, 53, 107} (54 / 53)
        (by norm_num) (by omega)
        (by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num [bw])
        (hout {11, 23, 47, 53, 107} (54 / 53) 108 (by norm_num) (by norm_num) (by norm_num) (by
          intro q hs hlt hqn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqn
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | (norm_num at hqn; done)
            | (norm_num at hlt; done)
            | (norm_num [bw]; done)))
        (fun q hq => hw0 q (hL3sub q hq))
      simpa [Finset.prod_insert, mul_assoc] using this
    · have hk4' : k = 4 := by omega
      rw [if_neg (show k ≠ 3 by omega)]
      have hc7 : ({11, 23, 47, 53, 107, 71, 191} : Finset ℕ).card = 7 := by decide
      have := top_bound (L.filter (fun q => 3 ∣ q + 1)) {11, 23, 47, 53, 107, 71, 191} (96 / 95)
        (by norm_num) (by omega)
        (by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [bw])
        (hout {11, 23, 47, 53, 107, 71, 191} (96 / 95) 192 (by norm_num) (by norm_num) (by norm_num) (by
          intro q hs hlt hqn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqn
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | (norm_num at hqn; done)
            | (norm_num at hlt; done)
            | (norm_num [bw]; done)))
        (fun q hq => hw0 q (hL3sub q hq))
      simpa [Finset.prod_insert, mul_assoc] using this
  -- bound on the other leaves: q + 1 is a power of 2
  have hL0sub : ∀ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), q ∈ L := fun q hq =>
    (Finset.mem_filter.mp hq).1
  have hL0bound : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), bw q ≤ bw 31 * bw 127 * (8192 / 8188) := by
    have hpow : ∀ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), ∃ i, q + 1 = 2 ^ i := by
      intro q hq
      obtain ⟨i, j, he⟩ := hform q (hL0sub q hq)
      have h3 := (Finset.mem_filter.mp hq).2
      have hj : j = 0 := by
        by_contra hj
        exact h3 (he ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hj) _)
      exact ⟨i, by rw [he, hj, pow_zero, mul_one]⟩
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ 3 ∣ q + 1))
      (fun q => q < 8191)]
    have hsmall : ∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => q < 8191), bw q ≤
        bw 31 * bw 127 := by
      have hsub : (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => q < 8191) ⊆ {31, 127} := by
        intro q hq
        obtain ⟨hq0, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨i, hi⟩ := hpow q hq0
        obtain ⟨n2, n3, n5, n7, n17⟩ := hnot q (hL0sub q hq0)
        rcases mersenne_small (hP q (hLT (hL0sub q hq0))).1 hi hlt with h | h | h | h
        · exact absurd h n3
        · exact absurd h n7
        · simp [h]
        · simp [h]
      calc ∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => q < 8191), bw q
          ≤ ∏ q ∈ ({31, 127} : Finset ℕ), bw q :=
            Finset.prod_le_prod_of_subset_of_one_le hsub
              (fun q hq => hw0 q (hL0sub q (Finset.mem_filter.mp hq).1))
              (fun q hq _ => bw_one_le (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                omega))
        _ = bw 31 * bw 127 := by rw [Finset.prod_pair (by norm_num)]
    have hbig : ∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ q < 8191), bw q ≤
        8192 / 8188 := by
      have htb := tail_bound ((L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ q < 8191)).card
        ((L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ q < 8191)) 8191 rfl (by norm_num)
        (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
        (fun q hq q' hq' hlt => by
          obtain ⟨i, hi⟩ := hpow q (Finset.mem_filter.mp hq).1
          obtain ⟨i', hi'⟩ := hpow q' (Finset.mem_filter.mp hq').1
          have hii : i < i' := by
            by_contra hcon
            have : 2 ^ i' ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have : 2 ^ (i + 1) ≤ 2 ^ i' := Nat.pow_le_pow_right (by norm_num) hii
          rw [pow_succ] at this
          omega)
      refine le_trans (Finset.prod_le_prod
        (fun q hq => hw0 q (hL0sub q (Finset.mem_filter.mp hq).1))
        (fun q hq => bw_le_B (hq2 q (hL0sub q (Finset.mem_filter.mp hq).1)))) ?_
      refine htb.trans ?_
      norm_num
    exact mul_le_mul hsmall hbig (Finset.prod_nonneg fun q hq =>
      hw0 q (hL0sub q (Finset.mem_filter.mp hq).1)) (by norm_num [bw])
  have hLsplit : ∏ q ∈ L, bw q = (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), bw q) *
      ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), bw q :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) bw).symm
  have hL3_0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), bw q :=
    Finset.prod_nonneg fun q hq => hw0 q (Finset.mem_filter.mp hq).1
  have hL0_0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), bw q :=
    Finset.prod_nonneg fun q hq => hw0 q (Finset.mem_filter.mp hq).1
  have h1024 : (1024 : ℚ) ≤ 2 ^ p := by
    calc (1024 : ℚ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
  have hc : 1 + 1 / (2 : ℚ) ^ p ≤ 1025 / 1024 := by
    have : 1 / (2 : ℚ) ^ p ≤ 1 / 1024 := one_div_le_one_div_of_le (by norm_num) h1024
    linarith
  rw [hLsplit] at hineq
  rcases Nat.lt_or_ge k 4 with hk | hk
  · have hk3' : k = 3 := by omega
    rw [if_pos hk3'] at hL3bound
    have hx : ((2 ^ (3 * k + 1) : ℕ) : ℚ) / ((9 ^ k : ℕ) : ℚ) = 1024 / 729 := by
      rw [hk3']; norm_num
    rw [hx] at hineq
    have h1 : (1 + 1 / (2 : ℚ) ^ p) * (1024 / 729) * ((∏ q ∈ L.filter (fun q => 3 ∣ q + 1), bw q) *
        ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), bw q) ≤
        (1025 / 1024) * (1024 / 729) * ((bw 11 * bw 23 * bw 47 * bw 53 * bw 107) *
          (bw 31 * bw 127 * (8192 / 8188))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc (by norm_num))
        (mul_le_mul hL3bound hL0bound hL0_0 (by norm_num [bw])) (mul_nonneg hL3_0 hL0_0)
        (by norm_num)
    have h2 : (1025 / 1024) * (1024 / 729) * ((bw 11 * bw 23 * bw 47 * bw 53 * bw 107) *
        (bw 31 * bw 127 * (8192 / 8188))) < (2 : ℚ) := by norm_num [bw]
    linarith
  · have hk4' : k = 4 := by omega
    rw [if_neg (show k ≠ 3 by omega)] at hL3bound
    have hx : ((2 ^ (3 * k + 1) : ℕ) : ℚ) / ((9 ^ k : ℕ) : ℚ) = 8192 / 6561 := by
      rw [hk4']; norm_num
    rw [hx] at hineq
    have h1 : (1 + 1 / (2 : ℚ) ^ p) * (8192 / 6561) * ((∏ q ∈ L.filter (fun q => 3 ∣ q + 1), bw q) *
        ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), bw q) ≤
        (1025 / 1024) * (8192 / 6561) * ((bw 11 * bw 23 * bw 47 * bw 53 * bw 107 * bw 71 * bw 191) *
          (bw 31 * bw 127 * (8192 / 8188))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc (by norm_num))
        (mul_le_mul hL3bound hL0bound hL0_0 (by norm_num [bw])) (mul_nonneg hL3_0 hL0_0)
        (by norm_num)
    have h2 : (1025 / 1024) * (8192 / 6561) * ((bw 11 * bw 23 * bw 47 * bw 53 * bw 107 * bw 71 *
        bw 191) * (bw 31 * bw 127 * (8192 / 8188))) < (2 : ℚ) := by norm_num [bw]
    linarith

end OMA.Agent4Five

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hp hp400 hp3 k hk3 hk4 T hT E
  exact OMA.Agent4Five.five_mem p hp hp400 hp3 k hk3 hk4 T hT E
