import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1 (5 is the only repeated odd prime of the unitary
-- perfect number n, e = v5(n) > 283 is even, e is no odd multiple of any d with 3 <= d <= 283, d != 4,
-- with the parent's conditions on a = padicValNat 2 n) by the exact power of 2 in e, with new excluded
-- classes of e proved below.  Proving H1, H2 and H3 proves the step.
--
-- Notation as in the parent files: P = the simple odd primes of n, and the balance equation is
--   (2^a + 1)(1 + 5^e) prod_P (p + 1) = 2^(a+1) 5^e prod_P p,
-- in which every odd prime other than 5 occurs exactly once on the left.  e is an ODD MULTIPLE of d
-- when e mod 2d = d; then 1 + 5^d divides 1 + 5^e, so the odd primes of 1 + 5^d are simple primes of n.
-- When e is an odd multiple of d, e and d have the same power of 2.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files:
--   w5_c512: e is no odd multiple of 512 (19457 divides 5^512 + 1 and 9 divides 19458).
--   w5_classes: with the parent's classes d = 8, 16, ..., 256 this leaves v2(e) = 1, v2(e) = 2 or 1024 | e.
--   w5_sieve1: e is no odd multiple of any of 204 values, 298 <= d <= 5314, d = 2 mod 4;
--   w5_sieve2: e is no odd multiple of any of 200 values, 292 <= d <= 10012, d = 4 mod 8;
--   w5_sieve3: e is no odd multiple of any of 13 values, 2048 <= d <= 37888, 1024 | d.
--   None of these values is an odd multiple of a class already excluded upstream.
--   Each case: primes q of 5^d + 1 are simple primes of n, odd primes other than 5 of p + 1 for a
--   simple p are simple again, and the chain ends in a prime with two sources on the left, a square
--   dividing some p + 1 or 5^d + 1, or a prime dividing both 5^d + 1 and some p + 1.  The comment on
--   each case names the contradiction.  Primes above 4.3 * 10^7 carry a Lucas certificate (lp_<p>).
-- The classes d = 2, 4 and 1024 are not sieved: 1 + 5^2 = 2 * 13 and 1 + 5^4 = 2 * 313 give consistent
-- chains ({13, 7}, {313, 157, 79}), and no contradiction was found for d = 1024.
--
-- H1 (OPEN): e = 2 mod 4.   H2 (OPEN): e = 4 mod 8.   H3 (OPEN): 1024 divides e.
-- Each H keeps every condition of the parent step and adds its class and its new excluded classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1 hiding H1 H2 main

-- H1: a is bounded when e = 2 mod 4.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    n.factorization 5 % 4 = 2 →
    (∀ d ∈ (({298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694} : Finset ℕ) ∪
      ({734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154} : Finset ℕ) ∪
      ({1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774} : Finset ℕ) ∪
      ({1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434} : Finset ℕ) ∪
      ({2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062} : Finset ℕ) ∪
      ({3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754} : Finset ℕ) ∪
      ({3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474} : Finset ℕ) ∪
      ({4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114} : Finset ℕ) ∪
      ({5182, 5234, 5266, 5314} : Finset ℕ)),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when e = 4 mod 8.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    n.factorization 5 % 8 = 4 →
    (∀ d ∈ (({292, 356, 388, 428, 436, 524, 548, 604, 652, 692, 716, 724, 772, 916, 932, 956, 964, 1004, 1076, 1084, 1124, 1132, 1172, 1244, 1252} : Finset ℕ) ∪
      ({1268, 1324, 1388, 1396, 1436, 1492, 1588, 1604, 1676, 1724, 1732, 1756, 1796, 1844, 1868, 1916, 1964, 2036, 2084, 2092, 2164, 2228, 2284, 2308, 2396} : Finset ℕ) ∪
      ({2452, 2476, 2524, 2564, 2636, 2644, 2708, 2732, 2804, 2908, 2932, 2956, 2972, 3028, 3044, 3092, 3188, 3236, 3244, 3284, 3292, 3308, 3356, 3412, 3428} : Finset ℕ) ∪
      ({3452, 3508, 3524, 3548, 3644, 3676, 3716, 3748, 3788, 3868, 3908, 3932, 3964, 3988, 4036, 4124, 4156, 4244, 4276, 4364, 4372, 4388, 4412, 4492, 4516} : Finset ℕ) ∪
      ({4604, 4612, 4748, 4852, 4868, 4916, 4924, 4996, 5036, 5108, 5116, 5132, 5156, 5228, 5276, 5308, 5468, 5492, 5636, 5692, 5708, 5716, 5732, 5756, 5804} : Finset ℕ) ∪
      ({5812, 5924, 5948, 5956, 5996, 6044, 6212, 6236, 6316, 6332, 6388, 6436, 6476, 6484, 6508, 6548, 6668, 6772, 6796, 6884, 6892, 6932, 6964, 7012, 7148} : Finset ℕ) ∪
      ({7204, 7292, 7324, 7388, 7444, 7508, 7516, 7652, 7732, 7796, 7804, 7892, 7916, 7972, 7996, 8012, 8108, 8116, 8156, 8212, 8276, 8332, 8452, 8516, 8524} : Finset ℕ) ∪
      ({8548, 8572, 8612, 8828, 8852, 8972, 9148, 9172, 9188, 9236, 9356, 9364, 9388, 9404, 9508, 9524, 9556, 9644, 9668, 9692, 9748, 9788, 9868, 9892, 10012} : Finset ℕ)),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

-- H3: a is bounded when 1024 divides e.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    n.factorization 5 % 1024 = 0 →
    (∀ d ∈ (({2048, 3072, 5120, 7168, 8192, 11264, 13312, 20480, 23552, 29696, 31744, 32768, 37888} : Finset ℕ)),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

-- Section 1. Lucas certificates and the new sieve.

theorem lp_46089809 : Nat.Prime 46089809 := by
  refine lucas_primality 46089809 (3 : ZMod 46089809) ?_ (fun q hq hd => ?_)
  · rw [show 46089809 - 1 = 46089808 from by norm_num]
    reduce_mod_char
  · have e : 46089809 - 1 = [2 ^ 4, 31 ^ 1, 43 ^ 1, 2161 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46089809 - 1) / 2 = 23044904 from by norm_num]
      have h2 : (3 : ZMod 46089809) ^ 23044904 = ((46089808 : ℕ) : ZMod 46089809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46089809 - 1) / 31 = 1486768 from by norm_num]
      have h2 : (3 : ZMod 46089809) ^ 1486768 = ((25718870 : ℕ) : ZMod 46089809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46089809 - 1) / 43 = 1071856 from by norm_num]
      have h2 : (3 : ZMod 46089809) ^ 1071856 = ((14784392 : ℕ) : ZMod 46089809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46089809 - 1) / 2161 = 21328 from by norm_num]
      have h2 : (3 : ZMod 46089809) ^ 21328 = ((9322525 : ℕ) : ZMod 46089809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_46935853 : Nat.Prime 46935853 := by
  refine lucas_primality 46935853 (2 : ZMod 46935853) ?_ (fun q hq hd => ?_)
  · rw [show 46935853 - 1 = 46935852 from by norm_num]
    reduce_mod_char
  · have e : 46935853 - 1 = [2 ^ 2, 3 ^ 1, 19 ^ 1, 139 ^ 1, 1481 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46935853 - 1) / 2 = 23467926 from by norm_num]
      have h2 : (2 : ZMod 46935853) ^ 23467926 = ((46935852 : ℕ) : ZMod 46935853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46935853 - 1) / 3 = 15645284 from by norm_num]
      have h2 : (2 : ZMod 46935853) ^ 15645284 = ((46787485 : ℕ) : ZMod 46935853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46935853 - 1) / 19 = 2470308 from by norm_num]
      have h2 : (2 : ZMod 46935853) ^ 2470308 = ((18196243 : ℕ) : ZMod 46935853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46935853 - 1) / 139 = 337668 from by norm_num]
      have h2 : (2 : ZMod 46935853) ^ 337668 = ((22934120 : ℕ) : ZMod 46935853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46935853 - 1) / 1481 = 31692 from by norm_num]
      have h2 : (2 : ZMod 46935853) ^ 31692 = ((34679071 : ℕ) : ZMod 46935853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_50077273 : Nat.Prime 50077273 := by
  refine lucas_primality 50077273 (10 : ZMod 50077273) ?_ (fun q hq hd => ?_)
  · rw [show 50077273 - 1 = 50077272 from by norm_num]
    reduce_mod_char
  · have e : 50077273 - 1 = [2 ^ 3, 3 ^ 1, 7 ^ 1, 173 ^ 1, 1723 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50077273 - 1) / 2 = 25038636 from by norm_num]
      have h2 : (10 : ZMod 50077273) ^ 25038636 = ((50077272 : ℕ) : ZMod 50077273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50077273 - 1) / 3 = 16692424 from by norm_num]
      have h2 : (10 : ZMod 50077273) ^ 16692424 = ((37857126 : ℕ) : ZMod 50077273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50077273 - 1) / 7 = 7153896 from by norm_num]
      have h2 : (10 : ZMod 50077273) ^ 7153896 = ((31241813 : ℕ) : ZMod 50077273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50077273 - 1) / 173 = 289464 from by norm_num]
      have h2 : (10 : ZMod 50077273) ^ 289464 = ((34891753 : ℕ) : ZMod 50077273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50077273 - 1) / 1723 = 29064 from by norm_num]
      have h2 : (10 : ZMod 50077273) ^ 29064 = ((12028470 : ℕ) : ZMod 50077273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_51230561 : Nat.Prime 51230561 := by
  refine lucas_primality 51230561 (6 : ZMod 51230561) ?_ (fun q hq hd => ?_)
  · rw [show 51230561 - 1 = 51230560 from by norm_num]
    reduce_mod_char
  · have e : 51230561 - 1 = [2 ^ 5, 5 ^ 1, 199 ^ 1, 1609 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51230561 - 1) / 2 = 25615280 from by norm_num]
      have h2 : (6 : ZMod 51230561) ^ 25615280 = ((51230560 : ℕ) : ZMod 51230561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51230561 - 1) / 5 = 10246112 from by norm_num]
      have h2 : (6 : ZMod 51230561) ^ 10246112 = ((3733776 : ℕ) : ZMod 51230561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51230561 - 1) / 199 = 257440 from by norm_num]
      have h2 : (6 : ZMod 51230561) ^ 257440 = ((25201993 : ℕ) : ZMod 51230561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51230561 - 1) / 1609 = 31840 from by norm_num]
      have h2 : (6 : ZMod 51230561) ^ 31840 = ((39256153 : ℕ) : ZMod 51230561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_51379093 : Nat.Prime 51379093 := by
  refine lucas_primality 51379093 (2 : ZMod 51379093) ?_ (fun q hq hd => ?_)
  · rw [show 51379093 - 1 = 51379092 from by norm_num]
    reduce_mod_char
  · have e : 51379093 - 1 = [2 ^ 2, 3 ^ 2, 1097 ^ 1, 1301 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51379093 - 1) / 2 = 25689546 from by norm_num]
      have h2 : (2 : ZMod 51379093) ^ 25689546 = ((51379092 : ℕ) : ZMod 51379093) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51379093 - 1) / 3 = 17126364 from by norm_num]
      have h2 : (2 : ZMod 51379093) ^ 17126364 = ((26130810 : ℕ) : ZMod 51379093) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51379093 - 1) / 1097 = 46836 from by norm_num]
      have h2 : (2 : ZMod 51379093) ^ 46836 = ((2046823 : ℕ) : ZMod 51379093) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51379093 - 1) / 1301 = 39492 from by norm_num]
      have h2 : (2 : ZMod 51379093) ^ 39492 = ((848142 : ℕ) : ZMod 51379093) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_51524953 : Nat.Prime 51524953 := by
  refine lucas_primality 51524953 (10 : ZMod 51524953) ?_ (fun q hq hd => ?_)
  · rw [show 51524953 - 1 = 51524952 from by norm_num]
    reduce_mod_char
  · have e : 51524953 - 1 = [2 ^ 3, 3 ^ 1, 163 ^ 1, 13171 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51524953 - 1) / 2 = 25762476 from by norm_num]
      have h2 : (10 : ZMod 51524953) ^ 25762476 = ((51524952 : ℕ) : ZMod 51524953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51524953 - 1) / 3 = 17174984 from by norm_num]
      have h2 : (10 : ZMod 51524953) ^ 17174984 = ((11975196 : ℕ) : ZMod 51524953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51524953 - 1) / 163 = 316104 from by norm_num]
      have h2 : (10 : ZMod 51524953) ^ 316104 = ((4839645 : ℕ) : ZMod 51524953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (51524953 - 1) / 13171 = 3912 from by norm_num]
      have h2 : (10 : ZMod 51524953) ^ 3912 = ((5390752 : ℕ) : ZMod 51524953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_56643329 : Nat.Prime 56643329 := by
  refine lucas_primality 56643329 (3 : ZMod 56643329) ?_ (fun q hq hd => ?_)
  · rw [show 56643329 - 1 = 56643328 from by norm_num]
    reduce_mod_char
  · have e : 56643329 - 1 = [2 ^ 8, 7 ^ 1, 73 ^ 1, 433 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (56643329 - 1) / 2 = 28321664 from by norm_num]
      have h2 : (3 : ZMod 56643329) ^ 28321664 = ((56643328 : ℕ) : ZMod 56643329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (56643329 - 1) / 7 = 8091904 from by norm_num]
      have h2 : (3 : ZMod 56643329) ^ 8091904 = ((15694451 : ℕ) : ZMod 56643329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (56643329 - 1) / 73 = 775936 from by norm_num]
      have h2 : (3 : ZMod 56643329) ^ 775936 = ((23130751 : ℕ) : ZMod 56643329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (56643329 - 1) / 433 = 130816 from by norm_num]
      have h2 : (3 : ZMod 56643329) ^ 130816 = ((47999724 : ℕ) : ZMod 56643329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_57052769 : Nat.Prime 57052769 := by
  refine lucas_primality 57052769 (3 : ZMod 57052769) ?_ (fun q hq hd => ?_)
  · rw [show 57052769 - 1 = 57052768 from by norm_num]
    reduce_mod_char
  · have e : 57052769 - 1 = [2 ^ 5, 1151 ^ 1, 1549 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (57052769 - 1) / 2 = 28526384 from by norm_num]
      have h2 : (3 : ZMod 57052769) ^ 28526384 = ((57052768 : ℕ) : ZMod 57052769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (57052769 - 1) / 1151 = 49568 from by norm_num]
      have h2 : (3 : ZMod 57052769) ^ 49568 = ((42960561 : ℕ) : ZMod 57052769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (57052769 - 1) / 1549 = 36832 from by norm_num]
      have h2 : (3 : ZMod 57052769) ^ 36832 = ((478903 : ℕ) : ZMod 57052769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_60957601 : Nat.Prime 60957601 := by
  refine lucas_primality 60957601 (7 : ZMod 60957601) ?_ (fun q hq hd => ?_)
  · rw [show 60957601 - 1 = 60957600 from by norm_num]
    reduce_mod_char
  · have e : 60957601 - 1 = [2 ^ 5, 3 ^ 1, 5 ^ 2, 11 ^ 1, 2309 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60957601 - 1) / 2 = 30478800 from by norm_num]
      have h2 : (7 : ZMod 60957601) ^ 30478800 = ((60957600 : ℕ) : ZMod 60957601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60957601 - 1) / 3 = 20319200 from by norm_num]
      have h2 : (7 : ZMod 60957601) ^ 20319200 = ((59471890 : ℕ) : ZMod 60957601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60957601 - 1) / 5 = 12191520 from by norm_num]
      have h2 : (7 : ZMod 60957601) ^ 12191520 = ((18504699 : ℕ) : ZMod 60957601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60957601 - 1) / 11 = 5541600 from by norm_num]
      have h2 : (7 : ZMod 60957601) ^ 5541600 = ((16723650 : ℕ) : ZMod 60957601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (60957601 - 1) / 2309 = 26400 from by norm_num]
      have h2 : (7 : ZMod 60957601) ^ 26400 = ((17352359 : ℕ) : ZMod 60957601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_61939609 : Nat.Prime 61939609 := by
  refine lucas_primality 61939609 (11 : ZMod 61939609) ?_ (fun q hq hd => ?_)
  · rw [show 61939609 - 1 = 61939608 from by norm_num]
    reduce_mod_char
  · have e : 61939609 - 1 = [2 ^ 3, 3 ^ 1, 43 ^ 1, 47 ^ 1, 1277 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61939609 - 1) / 2 = 30969804 from by norm_num]
      have h2 : (11 : ZMod 61939609) ^ 30969804 = ((61939608 : ℕ) : ZMod 61939609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61939609 - 1) / 3 = 20646536 from by norm_num]
      have h2 : (11 : ZMod 61939609) ^ 20646536 = ((1754942 : ℕ) : ZMod 61939609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61939609 - 1) / 43 = 1440456 from by norm_num]
      have h2 : (11 : ZMod 61939609) ^ 1440456 = ((19076065 : ℕ) : ZMod 61939609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61939609 - 1) / 47 = 1317864 from by norm_num]
      have h2 : (11 : ZMod 61939609) ^ 1317864 = ((11157725 : ℕ) : ZMod 61939609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (61939609 - 1) / 1277 = 48504 from by norm_num]
      have h2 : (11 : ZMod 61939609) ^ 48504 = ((20275546 : ℕ) : ZMod 61939609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_63161489 : Nat.Prime 63161489 := by
  refine lucas_primality 63161489 (3 : ZMod 63161489) ?_ (fun q hq hd => ?_)
  · rw [show 63161489 - 1 = 63161488 from by norm_num]
    reduce_mod_char
  · have e : 63161489 - 1 = [2 ^ 4, 13 ^ 1, 151 ^ 1, 2011 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63161489 - 1) / 2 = 31580744 from by norm_num]
      have h2 : (3 : ZMod 63161489) ^ 31580744 = ((63161488 : ℕ) : ZMod 63161489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63161489 - 1) / 13 = 4858576 from by norm_num]
      have h2 : (3 : ZMod 63161489) ^ 4858576 = ((24548191 : ℕ) : ZMod 63161489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63161489 - 1) / 151 = 418288 from by norm_num]
      have h2 : (3 : ZMod 63161489) ^ 418288 = ((25416521 : ℕ) : ZMod 63161489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63161489 - 1) / 2011 = 31408 from by norm_num]
      have h2 : (3 : ZMod 63161489) ^ 31408 = ((13694819 : ℕ) : ZMod 63161489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_64513013 : Nat.Prime 64513013 := by
  refine lucas_primality 64513013 (2 : ZMod 64513013) ?_ (fun q hq hd => ?_)
  · rw [show 64513013 - 1 = 64513012 from by norm_num]
    reduce_mod_char
  · have e : 64513013 - 1 = [2 ^ 2, 1091 ^ 1, 14783 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64513013 - 1) / 2 = 32256506 from by norm_num]
      have h2 : (2 : ZMod 64513013) ^ 32256506 = ((64513012 : ℕ) : ZMod 64513013) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64513013 - 1) / 1091 = 59132 from by norm_num]
      have h2 : (2 : ZMod 64513013) ^ 59132 = ((26500769 : ℕ) : ZMod 64513013) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (64513013 - 1) / 14783 = 4364 from by norm_num]
      have h2 : (2 : ZMod 64513013) ^ 4364 = ((32948757 : ℕ) : ZMod 64513013) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_65628809 : Nat.Prime 65628809 := by
  refine lucas_primality 65628809 (17 : ZMod 65628809) ?_ (fun q hq hd => ?_)
  · rw [show 65628809 - 1 = 65628808 from by norm_num]
    reduce_mod_char
  · have e : 65628809 - 1 = [2 ^ 3, 7 ^ 1, 419 ^ 1, 2797 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65628809 - 1) / 2 = 32814404 from by norm_num]
      have h2 : (17 : ZMod 65628809) ^ 32814404 = ((65628808 : ℕ) : ZMod 65628809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65628809 - 1) / 7 = 9375544 from by norm_num]
      have h2 : (17 : ZMod 65628809) ^ 9375544 = ((25096694 : ℕ) : ZMod 65628809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65628809 - 1) / 419 = 156632 from by norm_num]
      have h2 : (17 : ZMod 65628809) ^ 156632 = ((43292003 : ℕ) : ZMod 65628809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (65628809 - 1) / 2797 = 23464 from by norm_num]
      have h2 : (17 : ZMod 65628809) ^ 23464 = ((21493477 : ℕ) : ZMod 65628809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_66694637 : Nat.Prime 66694637 := by
  refine lucas_primality 66694637 (2 : ZMod 66694637) ?_ (fun q hq hd => ?_)
  · rw [show 66694637 - 1 = 66694636 from by norm_num]
    reduce_mod_char
  · have e : 66694637 - 1 = [2 ^ 2, 19 ^ 1, 439 ^ 1, 1999 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66694637 - 1) / 2 = 33347318 from by norm_num]
      have h2 : (2 : ZMod 66694637) ^ 33347318 = ((66694636 : ℕ) : ZMod 66694637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66694637 - 1) / 19 = 3510244 from by norm_num]
      have h2 : (2 : ZMod 66694637) ^ 3510244 = ((18586276 : ℕ) : ZMod 66694637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66694637 - 1) / 439 = 151924 from by norm_num]
      have h2 : (2 : ZMod 66694637) ^ 151924 = ((23998006 : ℕ) : ZMod 66694637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66694637 - 1) / 1999 = 33364 from by norm_num]
      have h2 : (2 : ZMod 66694637) ^ 33364 = ((39147804 : ℕ) : ZMod 66694637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_69287993 : Nat.Prime 69287993 := by
  refine lucas_primality 69287993 (3 : ZMod 69287993) ?_ (fun q hq hd => ?_)
  · rw [show 69287993 - 1 = 69287992 from by norm_num]
    reduce_mod_char
  · have e : 69287993 - 1 = [2 ^ 3, 797 ^ 1, 10867 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69287993 - 1) / 2 = 34643996 from by norm_num]
      have h2 : (3 : ZMod 69287993) ^ 34643996 = ((69287992 : ℕ) : ZMod 69287993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69287993 - 1) / 797 = 86936 from by norm_num]
      have h2 : (3 : ZMod 69287993) ^ 86936 = ((54003285 : ℕ) : ZMod 69287993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69287993 - 1) / 10867 = 6376 from by norm_num]
      have h2 : (3 : ZMod 69287993) ^ 6376 = ((30228907 : ℕ) : ZMod 69287993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_72552457 : Nat.Prime 72552457 := by
  refine lucas_primality 72552457 (7 : ZMod 72552457) ?_ (fun q hq hd => ?_)
  · rw [show 72552457 - 1 = 72552456 from by norm_num]
    reduce_mod_char
  · have e : 72552457 - 1 = [2 ^ 3, 3 ^ 3, 383 ^ 1, 877 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72552457 - 1) / 2 = 36276228 from by norm_num]
      have h2 : (7 : ZMod 72552457) ^ 36276228 = ((72552456 : ℕ) : ZMod 72552457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72552457 - 1) / 3 = 24184152 from by norm_num]
      have h2 : (7 : ZMod 72552457) ^ 24184152 = ((38205607 : ℕ) : ZMod 72552457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72552457 - 1) / 383 = 189432 from by norm_num]
      have h2 : (7 : ZMod 72552457) ^ 189432 = ((60168858 : ℕ) : ZMod 72552457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72552457 - 1) / 877 = 82728 from by norm_num]
      have h2 : (7 : ZMod 72552457) ^ 82728 = ((70604822 : ℕ) : ZMod 72552457) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_74455261 : Nat.Prime 74455261 := by
  refine lucas_primality 74455261 (7 : ZMod 74455261) ?_ (fun q hq hd => ?_)
  · rw [show 74455261 - 1 = 74455260 from by norm_num]
    reduce_mod_char
  · have e : 74455261 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 11 ^ 1, 97 ^ 1, 1163 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 2 = 37227630 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 37227630 = ((74455260 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 3 = 24818420 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 24818420 = ((68832078 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 5 = 14891052 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 14891052 = ((61085621 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 11 = 6768660 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 6768660 = ((46902954 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 97 = 767580 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 767580 = ((29539629 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74455261 - 1) / 1163 = 64020 from by norm_num]
      have h2 : (7 : ZMod 74455261) ^ 64020 = ((43904720 : ℕ) : ZMod 74455261) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_75382921 : Nat.Prime 75382921 := by
  refine lucas_primality 75382921 (14 : ZMod 75382921) ?_ (fun q hq hd => ?_)
  · rw [show 75382921 - 1 = 75382920 from by norm_num]
    reduce_mod_char
  · have e : 75382921 - 1 = [2 ^ 3, 3 ^ 3, 5 ^ 1, 223 ^ 1, 313 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75382921 - 1) / 2 = 37691460 from by norm_num]
      have h2 : (14 : ZMod 75382921) ^ 37691460 = ((75382920 : ℕ) : ZMod 75382921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75382921 - 1) / 3 = 25127640 from by norm_num]
      have h2 : (14 : ZMod 75382921) ^ 25127640 = ((50454806 : ℕ) : ZMod 75382921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75382921 - 1) / 5 = 15076584 from by norm_num]
      have h2 : (14 : ZMod 75382921) ^ 15076584 = ((4857723 : ℕ) : ZMod 75382921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75382921 - 1) / 223 = 338040 from by norm_num]
      have h2 : (14 : ZMod 75382921) ^ 338040 = ((25484341 : ℕ) : ZMod 75382921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (75382921 - 1) / 313 = 240840 from by norm_num]
      have h2 : (14 : ZMod 75382921) ^ 240840 = ((59449843 : ℕ) : ZMod 75382921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_77780693 : Nat.Prime 77780693 := by
  refine lucas_primality 77780693 (2 : ZMod 77780693) ?_ (fun q hq hd => ?_)
  · rw [show 77780693 - 1 = 77780692 from by norm_num]
    reduce_mod_char
  · have e : 77780693 - 1 = [2 ^ 2, 11 ^ 1, 907 ^ 1, 1949 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (77780693 - 1) / 2 = 38890346 from by norm_num]
      have h2 : (2 : ZMod 77780693) ^ 38890346 = ((77780692 : ℕ) : ZMod 77780693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (77780693 - 1) / 11 = 7070972 from by norm_num]
      have h2 : (2 : ZMod 77780693) ^ 7070972 = ((76566582 : ℕ) : ZMod 77780693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (77780693 - 1) / 907 = 85756 from by norm_num]
      have h2 : (2 : ZMod 77780693) ^ 85756 = ((59200199 : ℕ) : ZMod 77780693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (77780693 - 1) / 1949 = 39908 from by norm_num]
      have h2 : (2 : ZMod 77780693) ^ 39908 = ((4990780 : ℕ) : ZMod 77780693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_82729877 : Nat.Prime 82729877 := by
  refine lucas_primality 82729877 (2 : ZMod 82729877) ?_ (fun q hq hd => ?_)
  · rw [show 82729877 - 1 = 82729876 from by norm_num]
    reduce_mod_char
  · have e : 82729877 - 1 = [2 ^ 2, 19 ^ 1, 653 ^ 1, 1667 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82729877 - 1) / 2 = 41364938 from by norm_num]
      have h2 : (2 : ZMod 82729877) ^ 41364938 = ((82729876 : ℕ) : ZMod 82729877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82729877 - 1) / 19 = 4354204 from by norm_num]
      have h2 : (2 : ZMod 82729877) ^ 4354204 = ((42156419 : ℕ) : ZMod 82729877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82729877 - 1) / 653 = 126692 from by norm_num]
      have h2 : (2 : ZMod 82729877) ^ 126692 = ((80560622 : ℕ) : ZMod 82729877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82729877 - 1) / 1667 = 49628 from by norm_num]
      have h2 : (2 : ZMod 82729877) ^ 49628 = ((73175770 : ℕ) : ZMod 82729877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_85399681 : Nat.Prime 85399681 := by
  refine lucas_primality 85399681 (7 : ZMod 85399681) ?_ (fun q hq hd => ?_)
  · rw [show 85399681 - 1 = 85399680 from by norm_num]
    reduce_mod_char
  · have e : 85399681 - 1 = [2 ^ 7, 3 ^ 1, 5 ^ 1, 19 ^ 1, 2341 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85399681 - 1) / 2 = 42699840 from by norm_num]
      have h2 : (7 : ZMod 85399681) ^ 42699840 = ((85399680 : ℕ) : ZMod 85399681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85399681 - 1) / 3 = 28466560 from by norm_num]
      have h2 : (7 : ZMod 85399681) ^ 28466560 = ((18868503 : ℕ) : ZMod 85399681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85399681 - 1) / 5 = 17079936 from by norm_num]
      have h2 : (7 : ZMod 85399681) ^ 17079936 = ((20008686 : ℕ) : ZMod 85399681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85399681 - 1) / 19 = 4494720 from by norm_num]
      have h2 : (7 : ZMod 85399681) ^ 4494720 = ((6358192 : ℕ) : ZMod 85399681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85399681 - 1) / 2341 = 36480 from by norm_num]
      have h2 : (7 : ZMod 85399681) ^ 36480 = ((38904282 : ℕ) : ZMod 85399681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_88157897 : Nat.Prime 88157897 := by
  refine lucas_primality 88157897 (3 : ZMod 88157897) ?_ (fun q hq hd => ?_)
  · rw [show 88157897 - 1 = 88157896 from by norm_num]
    reduce_mod_char
  · have e : 88157897 - 1 = [2 ^ 3, 23 ^ 1, 283 ^ 1, 1693 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (88157897 - 1) / 2 = 44078948 from by norm_num]
      have h2 : (3 : ZMod 88157897) ^ 44078948 = ((88157896 : ℕ) : ZMod 88157897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (88157897 - 1) / 23 = 3832952 from by norm_num]
      have h2 : (3 : ZMod 88157897) ^ 3832952 = ((83117411 : ℕ) : ZMod 88157897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (88157897 - 1) / 283 = 311512 from by norm_num]
      have h2 : (3 : ZMod 88157897) ^ 311512 = ((77528109 : ℕ) : ZMod 88157897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (88157897 - 1) / 1693 = 52072 from by norm_num]
      have h2 : (3 : ZMod 88157897) ^ 52072 = ((27647589 : ℕ) : ZMod 88157897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_92462329 : Nat.Prime 92462329 := by
  refine lucas_primality 92462329 (13 : ZMod 92462329) ?_ (fun q hq hd => ?_)
  · rw [show 92462329 - 1 = 92462328 from by norm_num]
    reduce_mod_char
  · have e : 92462329 - 1 = [2 ^ 3, 3 ^ 2, 7 ^ 1, 383 ^ 1, 479 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (92462329 - 1) / 2 = 46231164 from by norm_num]
      have h2 : (13 : ZMod 92462329) ^ 46231164 = ((92462328 : ℕ) : ZMod 92462329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (92462329 - 1) / 3 = 30820776 from by norm_num]
      have h2 : (13 : ZMod 92462329) ^ 30820776 = ((72370215 : ℕ) : ZMod 92462329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (92462329 - 1) / 7 = 13208904 from by norm_num]
      have h2 : (13 : ZMod 92462329) ^ 13208904 = ((48247517 : ℕ) : ZMod 92462329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (92462329 - 1) / 383 = 241416 from by norm_num]
      have h2 : (13 : ZMod 92462329) ^ 241416 = ((48079975 : ℕ) : ZMod 92462329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (92462329 - 1) / 479 = 193032 from by norm_num]
      have h2 : (13 : ZMod 92462329) ^ 193032 = ((31421671 : ℕ) : ZMod 92462329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_93375281 : Nat.Prime 93375281 := by
  refine lucas_primality 93375281 (3 : ZMod 93375281) ?_ (fun q hq hd => ?_)
  · rw [show 93375281 - 1 = 93375280 from by norm_num]
    reduce_mod_char
  · have e : 93375281 - 1 = [2 ^ 4, 5 ^ 1, 269 ^ 1, 4339 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (93375281 - 1) / 2 = 46687640 from by norm_num]
      have h2 : (3 : ZMod 93375281) ^ 46687640 = ((93375280 : ℕ) : ZMod 93375281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (93375281 - 1) / 5 = 18675056 from by norm_num]
      have h2 : (3 : ZMod 93375281) ^ 18675056 = ((57255716 : ℕ) : ZMod 93375281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (93375281 - 1) / 269 = 347120 from by norm_num]
      have h2 : (3 : ZMod 93375281) ^ 347120 = ((75537117 : ℕ) : ZMod 93375281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (93375281 - 1) / 4339 = 21520 from by norm_num]
      have h2 : (3 : ZMod 93375281) ^ 21520 = ((26881167 : ℕ) : ZMod 93375281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_95230477 : Nat.Prime 95230477 := by
  refine lucas_primality 95230477 (2 : ZMod 95230477) ?_ (fun q hq hd => ?_)
  · rw [show 95230477 - 1 = 95230476 from by norm_num]
    reduce_mod_char
  · have e : 95230477 - 1 = [2 ^ 2, 3 ^ 2, 11 ^ 1, 101 ^ 1, 2381 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95230477 - 1) / 2 = 47615238 from by norm_num]
      have h2 : (2 : ZMod 95230477) ^ 47615238 = ((95230476 : ℕ) : ZMod 95230477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95230477 - 1) / 3 = 31743492 from by norm_num]
      have h2 : (2 : ZMod 95230477) ^ 31743492 = ((23319487 : ℕ) : ZMod 95230477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95230477 - 1) / 11 = 8657316 from by norm_num]
      have h2 : (2 : ZMod 95230477) ^ 8657316 = ((84812325 : ℕ) : ZMod 95230477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95230477 - 1) / 101 = 942876 from by norm_num]
      have h2 : (2 : ZMod 95230477) ^ 942876 = ((11759518 : ℕ) : ZMod 95230477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95230477 - 1) / 2381 = 39996 from by norm_num]
      have h2 : (2 : ZMod 95230477) ^ 39996 = ((88250718 : ℕ) : ZMod 95230477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_96682921 : Nat.Prime 96682921 := by
  refine lucas_primality 96682921 (7 : ZMod 96682921) ?_ (fun q hq hd => ?_)
  · rw [show 96682921 - 1 = 96682920 from by norm_num]
    reduce_mod_char
  · have e : 96682921 - 1 = [2 ^ 3, 3 ^ 1, 5 ^ 1, 41 ^ 1, 43 ^ 1, 457 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 2 = 48341460 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 48341460 = ((96682920 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 3 = 32227640 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 32227640 = ((14049344 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 5 = 19336584 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 19336584 = ((24513150 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 41 = 2358120 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 2358120 = ((47726664 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 43 = 2248440 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 2248440 = ((9345477 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (96682921 - 1) / 457 = 211560 from by norm_num]
      have h2 : (7 : ZMod 96682921) ^ 211560 = ((31802109 : ℕ) : ZMod 96682921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_98930081 : Nat.Prime 98930081 := by
  refine lucas_primality 98930081 (6 : ZMod 98930081) ?_ (fun q hq hd => ?_)
  · rw [show 98930081 - 1 = 98930080 from by norm_num]
    reduce_mod_char
  · have e : 98930081 - 1 = [2 ^ 5, 5 ^ 1, 263 ^ 1, 2351 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (98930081 - 1) / 2 = 49465040 from by norm_num]
      have h2 : (6 : ZMod 98930081) ^ 49465040 = ((98930080 : ℕ) : ZMod 98930081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (98930081 - 1) / 5 = 19786016 from by norm_num]
      have h2 : (6 : ZMod 98930081) ^ 19786016 = ((3928439 : ℕ) : ZMod 98930081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (98930081 - 1) / 263 = 376160 from by norm_num]
      have h2 : (6 : ZMod 98930081) ^ 376160 = ((49375755 : ℕ) : ZMod 98930081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (98930081 - 1) / 2351 = 42080 from by norm_num]
      have h2 : (6 : ZMod 98930081) ^ 42080 = ((39688818 : ℕ) : ZMod 98930081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_103862393 : Nat.Prime 103862393 := by
  refine lucas_primality 103862393 (3 : ZMod 103862393) ?_ (fun q hq hd => ?_)
  · rw [show 103862393 - 1 = 103862392 from by norm_num]
    reduce_mod_char
  · have e : 103862393 - 1 = [2 ^ 3, 521 ^ 1, 24919 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (103862393 - 1) / 2 = 51931196 from by norm_num]
      have h2 : (3 : ZMod 103862393) ^ 51931196 = ((103862392 : ℕ) : ZMod 103862393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (103862393 - 1) / 521 = 199352 from by norm_num]
      have h2 : (3 : ZMod 103862393) ^ 199352 = ((44686749 : ℕ) : ZMod 103862393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (103862393 - 1) / 24919 = 4168 from by norm_num]
      have h2 : (3 : ZMod 103862393) ^ 4168 = ((22508191 : ℕ) : ZMod 103862393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_106328153 : Nat.Prime 106328153 := by
  refine lucas_primality 106328153 (3 : ZMod 106328153) ?_ (fun q hq hd => ?_)
  · rw [show 106328153 - 1 = 106328152 from by norm_num]
    reduce_mod_char
  · have e : 106328153 - 1 = [2 ^ 3, 7 ^ 1, 29 ^ 1, 233 ^ 1, 281 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106328153 - 1) / 2 = 53164076 from by norm_num]
      have h2 : (3 : ZMod 106328153) ^ 53164076 = ((106328152 : ℕ) : ZMod 106328153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106328153 - 1) / 7 = 15189736 from by norm_num]
      have h2 : (3 : ZMod 106328153) ^ 15189736 = ((22858431 : ℕ) : ZMod 106328153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106328153 - 1) / 29 = 3666488 from by norm_num]
      have h2 : (3 : ZMod 106328153) ^ 3666488 = ((30930008 : ℕ) : ZMod 106328153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106328153 - 1) / 233 = 456344 from by norm_num]
      have h2 : (3 : ZMod 106328153) ^ 456344 = ((103812309 : ℕ) : ZMod 106328153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (106328153 - 1) / 281 = 378392 from by norm_num]
      have h2 : (3 : ZMod 106328153) ^ 378392 = ((66811705 : ℕ) : ZMod 106328153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_107542081 : Nat.Prime 107542081 := by
  refine lucas_primality 107542081 (14 : ZMod 107542081) ?_ (fun q hq hd => ?_)
  · rw [show 107542081 - 1 = 107542080 from by norm_num]
    reduce_mod_char
  · have e : 107542081 - 1 = [2 ^ 6, 3 ^ 6, 5 ^ 1, 461 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107542081 - 1) / 2 = 53771040 from by norm_num]
      have h2 : (14 : ZMod 107542081) ^ 53771040 = ((107542080 : ℕ) : ZMod 107542081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107542081 - 1) / 3 = 35847360 from by norm_num]
      have h2 : (14 : ZMod 107542081) ^ 35847360 = ((7187645 : ℕ) : ZMod 107542081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107542081 - 1) / 5 = 21508416 from by norm_num]
      have h2 : (14 : ZMod 107542081) ^ 21508416 = ((55020867 : ℕ) : ZMod 107542081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (107542081 - 1) / 461 = 233280 from by norm_num]
      have h2 : (14 : ZMod 107542081) ^ 233280 = ((73391496 : ℕ) : ZMod 107542081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_110455897 : Nat.Prime 110455897 := by
  refine lucas_primality 110455897 (7 : ZMod 110455897) ?_ (fun q hq hd => ?_)
  · rw [show 110455897 - 1 = 110455896 from by norm_num]
    reduce_mod_char
  · have e : 110455897 - 1 = [2 ^ 3, 3 ^ 1, 29 ^ 1, 151 ^ 1, 1051 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (110455897 - 1) / 2 = 55227948 from by norm_num]
      have h2 : (7 : ZMod 110455897) ^ 55227948 = ((110455896 : ℕ) : ZMod 110455897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (110455897 - 1) / 3 = 36818632 from by norm_num]
      have h2 : (7 : ZMod 110455897) ^ 36818632 = ((20790480 : ℕ) : ZMod 110455897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (110455897 - 1) / 29 = 3808824 from by norm_num]
      have h2 : (7 : ZMod 110455897) ^ 3808824 = ((49055566 : ℕ) : ZMod 110455897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (110455897 - 1) / 151 = 731496 from by norm_num]
      have h2 : (7 : ZMod 110455897) ^ 731496 = ((59973848 : ℕ) : ZMod 110455897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (110455897 - 1) / 1051 = 105096 from by norm_num]
      have h2 : (7 : ZMod 110455897) ^ 105096 = ((39554090 : ℕ) : ZMod 110455897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_111603913 : Nat.Prime 111603913 := by
  refine lucas_primality 111603913 (13 : ZMod 111603913) ?_ (fun q hq hd => ?_)
  · rw [show 111603913 - 1 = 111603912 from by norm_num]
    reduce_mod_char
  · have e : 111603913 - 1 = [2 ^ 3, 3 ^ 1, 7 ^ 1, 17 ^ 1, 23 ^ 1, 1699 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 2 = 55801956 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 55801956 = ((111603912 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 3 = 37201304 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 37201304 = ((44182258 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 7 = 15943416 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 15943416 = ((47823110 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 17 = 6564936 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 6564936 = ((46551470 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 23 = 4852344 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 4852344 = ((72001259 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111603913 - 1) / 1699 = 65688 from by norm_num]
      have h2 : (13 : ZMod 111603913) ^ 65688 = ((83929842 : ℕ) : ZMod 111603913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_117452801 : Nat.Prime 117452801 := by
  refine lucas_primality 117452801 (3 : ZMod 117452801) ?_ (fun q hq hd => ?_)
  · rw [show 117452801 - 1 = 117452800 from by norm_num]
    reduce_mod_char
  · have e : 117452801 - 1 = [2 ^ 12, 5 ^ 2, 31 ^ 1, 37 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (117452801 - 1) / 2 = 58726400 from by norm_num]
      have h2 : (3 : ZMod 117452801) ^ 58726400 = ((117452800 : ℕ) : ZMod 117452801) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (117452801 - 1) / 5 = 23490560 from by norm_num]
      have h2 : (3 : ZMod 117452801) ^ 23490560 = ((15306510 : ℕ) : ZMod 117452801) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (117452801 - 1) / 31 = 3788800 from by norm_num]
      have h2 : (3 : ZMod 117452801) ^ 3788800 = ((95757122 : ℕ) : ZMod 117452801) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (117452801 - 1) / 37 = 3174400 from by norm_num]
      have h2 : (3 : ZMod 117452801) ^ 3174400 = ((90421988 : ℕ) : ZMod 117452801) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_125151997 : Nat.Prime 125151997 := by
  refine lucas_primality 125151997 (7 : ZMod 125151997) ?_ (fun q hq hd => ?_)
  · rw [show 125151997 - 1 = 125151996 from by norm_num]
    reduce_mod_char
  · have e : 125151997 - 1 = [2 ^ 2, 3 ^ 1, 1319 ^ 1, 7907 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125151997 - 1) / 2 = 62575998 from by norm_num]
      have h2 : (7 : ZMod 125151997) ^ 62575998 = ((125151996 : ℕ) : ZMod 125151997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125151997 - 1) / 3 = 41717332 from by norm_num]
      have h2 : (7 : ZMod 125151997) ^ 41717332 = ((6545946 : ℕ) : ZMod 125151997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125151997 - 1) / 1319 = 94884 from by norm_num]
      have h2 : (7 : ZMod 125151997) ^ 94884 = ((37753169 : ℕ) : ZMod 125151997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125151997 - 1) / 7907 = 15828 from by norm_num]
      have h2 : (7 : ZMod 125151997) ^ 15828 = ((99665486 : ℕ) : ZMod 125151997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_125288773 : Nat.Prime 125288773 := by
  refine lucas_primality 125288773 (2 : ZMod 125288773) ?_ (fun q hq hd => ?_)
  · rw [show 125288773 - 1 = 125288772 from by norm_num]
    reduce_mod_char
  · have e : 125288773 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 1, 881 ^ 1, 1693 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125288773 - 1) / 2 = 62644386 from by norm_num]
      have h2 : (2 : ZMod 125288773) ^ 62644386 = ((125288772 : ℕ) : ZMod 125288773) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125288773 - 1) / 3 = 41762924 from by norm_num]
      have h2 : (2 : ZMod 125288773) ^ 41762924 = ((20060312 : ℕ) : ZMod 125288773) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125288773 - 1) / 7 = 17898396 from by norm_num]
      have h2 : (2 : ZMod 125288773) ^ 17898396 = ((8980719 : ℕ) : ZMod 125288773) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125288773 - 1) / 881 = 142212 from by norm_num]
      have h2 : (2 : ZMod 125288773) ^ 142212 = ((48708964 : ℕ) : ZMod 125288773) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (125288773 - 1) / 1693 = 74004 from by norm_num]
      have h2 : (2 : ZMod 125288773) ^ 74004 = ((62644162 : ℕ) : ZMod 125288773) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_131399729 : Nat.Prime 131399729 := by
  refine lucas_primality 131399729 (3 : ZMod 131399729) ?_ (fun q hq hd => ?_)
  · rw [show 131399729 - 1 = 131399728 from by norm_num]
    reduce_mod_char
  · have e : 131399729 - 1 = [2 ^ 4, 37 ^ 1, 173 ^ 1, 1283 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131399729 - 1) / 2 = 65699864 from by norm_num]
      have h2 : (3 : ZMod 131399729) ^ 65699864 = ((131399728 : ℕ) : ZMod 131399729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131399729 - 1) / 37 = 3551344 from by norm_num]
      have h2 : (3 : ZMod 131399729) ^ 3551344 = ((31013400 : ℕ) : ZMod 131399729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131399729 - 1) / 173 = 759536 from by norm_num]
      have h2 : (3 : ZMod 131399729) ^ 759536 = ((103818607 : ℕ) : ZMod 131399729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131399729 - 1) / 1283 = 102416 from by norm_num]
      have h2 : (3 : ZMod 131399729) ^ 102416 = ((13118741 : ℕ) : ZMod 131399729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_141746873 : Nat.Prime 141746873 := by
  refine lucas_primality 141746873 (3 : ZMod 141746873) ?_ (fun q hq hd => ?_)
  · rw [show 141746873 - 1 = 141746872 from by norm_num]
    reduce_mod_char
  · have e : 141746873 - 1 = [2 ^ 3, 1949 ^ 1, 9091 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (141746873 - 1) / 2 = 70873436 from by norm_num]
      have h2 : (3 : ZMod 141746873) ^ 70873436 = ((141746872 : ℕ) : ZMod 141746873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (141746873 - 1) / 1949 = 72728 from by norm_num]
      have h2 : (3 : ZMod 141746873) ^ 72728 = ((138227016 : ℕ) : ZMod 141746873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (141746873 - 1) / 9091 = 15592 from by norm_num]
      have h2 : (3 : ZMod 141746873) ^ 15592 = ((21546311 : ℕ) : ZMod 141746873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_143286413 : Nat.Prime 143286413 := by
  refine lucas_primality 143286413 (2 : ZMod 143286413) ?_ (fun q hq hd => ?_)
  · rw [show 143286413 - 1 = 143286412 from by norm_num]
    reduce_mod_char
  · have e : 143286413 - 1 = [2 ^ 2, 23 ^ 1, 1039 ^ 1, 1499 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143286413 - 1) / 2 = 71643206 from by norm_num]
      have h2 : (2 : ZMod 143286413) ^ 71643206 = ((143286412 : ℕ) : ZMod 143286413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143286413 - 1) / 23 = 6229844 from by norm_num]
      have h2 : (2 : ZMod 143286413) ^ 6229844 = ((127916112 : ℕ) : ZMod 143286413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143286413 - 1) / 1039 = 137908 from by norm_num]
      have h2 : (2 : ZMod 143286413) ^ 137908 = ((818901 : ℕ) : ZMod 143286413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143286413 - 1) / 1499 = 95588 from by norm_num]
      have h2 : (2 : ZMod 143286413) ^ 95588 = ((37312777 : ℕ) : ZMod 143286413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_148910521 : Nat.Prime 148910521 := by
  refine lucas_primality 148910521 (13 : ZMod 148910521) ?_ (fun q hq hd => ?_)
  · rw [show 148910521 - 1 = 148910520 from by norm_num]
    reduce_mod_char
  · have e : 148910521 - 1 = [2 ^ 3, 3 ^ 1, 5 ^ 1, 11 ^ 1, 97 ^ 1, 1163 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 2 = 74455260 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 74455260 = ((148910520 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 3 = 49636840 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 49636840 = ((97308897 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 5 = 29782104 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 29782104 = ((47373989 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 11 = 13537320 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 13537320 = ((95899611 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 97 = 1535160 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 1535160 = ((135243759 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148910521 - 1) / 1163 = 128040 from by norm_num]
      have h2 : (13 : ZMod 148910521) ^ 128040 = ((125404110 : ℕ) : ZMod 148910521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_171971809 : Nat.Prime 171971809 := by
  refine lucas_primality 171971809 (47 : ZMod 171971809) ?_ (fun q hq hd => ?_)
  · rw [show 171971809 - 1 = 171971808 from by norm_num]
    reduce_mod_char
  · have e : 171971809 - 1 = [2 ^ 5, 3 ^ 1, 743 ^ 1, 2411 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (171971809 - 1) / 2 = 85985904 from by norm_num]
      have h2 : (47 : ZMod 171971809) ^ 85985904 = ((171971808 : ℕ) : ZMod 171971809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (171971809 - 1) / 3 = 57323936 from by norm_num]
      have h2 : (47 : ZMod 171971809) ^ 57323936 = ((149974059 : ℕ) : ZMod 171971809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (171971809 - 1) / 743 = 231456 from by norm_num]
      have h2 : (47 : ZMod 171971809) ^ 231456 = ((110556896 : ℕ) : ZMod 171971809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (171971809 - 1) / 2411 = 71328 from by norm_num]
      have h2 : (47 : ZMod 171971809) ^ 71328 = ((95457425 : ℕ) : ZMod 171971809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_196956233 : Nat.Prime 196956233 := by
  refine lucas_primality 196956233 (3 : ZMod 196956233) ?_ (fun q hq hd => ?_)
  · rw [show 196956233 - 1 = 196956232 from by norm_num]
    reduce_mod_char
  · have e : 196956233 - 1 = [2 ^ 3, 11 ^ 1, 1123 ^ 1, 1993 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (196956233 - 1) / 2 = 98478116 from by norm_num]
      have h2 : (3 : ZMod 196956233) ^ 98478116 = ((196956232 : ℕ) : ZMod 196956233) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (196956233 - 1) / 11 = 17905112 from by norm_num]
      have h2 : (3 : ZMod 196956233) ^ 17905112 = ((6722318 : ℕ) : ZMod 196956233) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (196956233 - 1) / 1123 = 175384 from by norm_num]
      have h2 : (3 : ZMod 196956233) ^ 175384 = ((40161737 : ℕ) : ZMod 196956233) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (196956233 - 1) / 1993 = 98824 from by norm_num]
      have h2 : (3 : ZMod 196956233) ^ 98824 = ((109667887 : ℕ) : ZMod 196956233) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_209834161 : Nat.Prime 209834161 := by
  refine lucas_primality 209834161 (7 : ZMod 209834161) ?_ (fun q hq hd => ?_)
  · rw [show 209834161 - 1 = 209834160 from by norm_num]
    reduce_mod_char
  · have e : 209834161 - 1 = [2 ^ 4, 3 ^ 1, 5 ^ 1, 797 ^ 1, 1097 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (209834161 - 1) / 2 = 104917080 from by norm_num]
      have h2 : (7 : ZMod 209834161) ^ 104917080 = ((209834160 : ℕ) : ZMod 209834161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (209834161 - 1) / 3 = 69944720 from by norm_num]
      have h2 : (7 : ZMod 209834161) ^ 69944720 = ((29967288 : ℕ) : ZMod 209834161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (209834161 - 1) / 5 = 41966832 from by norm_num]
      have h2 : (7 : ZMod 209834161) ^ 41966832 = ((84041721 : ℕ) : ZMod 209834161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (209834161 - 1) / 797 = 263280 from by norm_num]
      have h2 : (7 : ZMod 209834161) ^ 263280 = ((13253752 : ℕ) : ZMod 209834161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (209834161 - 1) / 1097 = 191280 from by norm_num]
      have h2 : (7 : ZMod 209834161) ^ 191280 = ((148058984 : ℕ) : ZMod 209834161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_232503319 : Nat.Prime 232503319 := by
  refine lucas_primality 232503319 (11 : ZMod 232503319) ?_ (fun q hq hd => ?_)
  · rw [show 232503319 - 1 = 232503318 from by norm_num]
    reduce_mod_char
  · have e : 232503319 - 1 = [2 ^ 1, 3 ^ 3, 1471 ^ 1, 2927 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (232503319 - 1) / 2 = 116251659 from by norm_num]
      have h2 : (11 : ZMod 232503319) ^ 116251659 = ((232503318 : ℕ) : ZMod 232503319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (232503319 - 1) / 3 = 77501106 from by norm_num]
      have h2 : (11 : ZMod 232503319) ^ 77501106 = ((105775973 : ℕ) : ZMod 232503319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (232503319 - 1) / 1471 = 158058 from by norm_num]
      have h2 : (11 : ZMod 232503319) ^ 158058 = ((69850059 : ℕ) : ZMod 232503319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (232503319 - 1) / 2927 = 79434 from by norm_num]
      have h2 : (11 : ZMod 232503319) ^ 79434 = ((596649 : ℕ) : ZMod 232503319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_243028609 : Nat.Prime 243028609 := by
  refine lucas_primality 243028609 (7 : ZMod 243028609) ?_ (fun q hq hd => ?_)
  · rw [show 243028609 - 1 = 243028608 from by norm_num]
    reduce_mod_char
  · have e : 243028609 - 1 = [2 ^ 7, 3 ^ 1, 769 ^ 1, 823 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243028609 - 1) / 2 = 121514304 from by norm_num]
      have h2 : (7 : ZMod 243028609) ^ 121514304 = ((243028608 : ℕ) : ZMod 243028609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243028609 - 1) / 3 = 81009536 from by norm_num]
      have h2 : (7 : ZMod 243028609) ^ 81009536 = ((136389425 : ℕ) : ZMod 243028609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243028609 - 1) / 769 = 316032 from by norm_num]
      have h2 : (7 : ZMod 243028609) ^ 316032 = ((227123260 : ℕ) : ZMod 243028609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (243028609 - 1) / 823 = 295296 from by norm_num]
      have h2 : (7 : ZMod 243028609) ^ 295296 = ((219819339 : ℕ) : ZMod 243028609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_246127033 : Nat.Prime 246127033 := by
  refine lucas_primality 246127033 (7 : ZMod 246127033) ?_ (fun q hq hd => ?_)
  · rw [show 246127033 - 1 = 246127032 from by norm_num]
    reduce_mod_char
  · have e : 246127033 - 1 = [2 ^ 3, 3 ^ 3, 293 ^ 1, 3889 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (246127033 - 1) / 2 = 123063516 from by norm_num]
      have h2 : (7 : ZMod 246127033) ^ 123063516 = ((246127032 : ℕ) : ZMod 246127033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (246127033 - 1) / 3 = 82042344 from by norm_num]
      have h2 : (7 : ZMod 246127033) ^ 82042344 = ((202505480 : ℕ) : ZMod 246127033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (246127033 - 1) / 293 = 840024 from by norm_num]
      have h2 : (7 : ZMod 246127033) ^ 840024 = ((112086339 : ℕ) : ZMod 246127033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (246127033 - 1) / 3889 = 63288 from by norm_num]
      have h2 : (7 : ZMod 246127033) ^ 63288 = ((58090915 : ℕ) : ZMod 246127033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_250303993 : Nat.Prime 250303993 := by
  refine lucas_primality 250303993 (15 : ZMod 250303993) ?_ (fun q hq hd => ?_)
  · rw [show 250303993 - 1 = 250303992 from by norm_num]
    reduce_mod_char
  · have e : 250303993 - 1 = [2 ^ 3, 3 ^ 1, 1319 ^ 1, 7907 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (250303993 - 1) / 2 = 125151996 from by norm_num]
      have h2 : (15 : ZMod 250303993) ^ 125151996 = ((250303992 : ℕ) : ZMod 250303993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (250303993 - 1) / 3 = 83434664 from by norm_num]
      have h2 : (15 : ZMod 250303993) ^ 83434664 = ((44551861 : ℕ) : ZMod 250303993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (250303993 - 1) / 1319 = 189768 from by norm_num]
      have h2 : (15 : ZMod 250303993) ^ 189768 = ((220213765 : ℕ) : ZMod 250303993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (250303993 - 1) / 7907 = 31656 from by norm_num]
      have h2 : (15 : ZMod 250303993) ^ 31656 = ((46762394 : ℕ) : ZMod 250303993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_256812961 : Nat.Prime 256812961 := by
  refine lucas_primality 256812961 (13 : ZMod 256812961) ?_ (fun q hq hd => ?_)
  · rw [show 256812961 - 1 = 256812960 from by norm_num]
    reduce_mod_char
  · have e : 256812961 - 1 = [2 ^ 5, 3 ^ 1, 5 ^ 1, 571 ^ 1, 937 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256812961 - 1) / 2 = 128406480 from by norm_num]
      have h2 : (13 : ZMod 256812961) ^ 128406480 = ((256812960 : ℕ) : ZMod 256812961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256812961 - 1) / 3 = 85604320 from by norm_num]
      have h2 : (13 : ZMod 256812961) ^ 85604320 = ((9504593 : ℕ) : ZMod 256812961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256812961 - 1) / 5 = 51362592 from by norm_num]
      have h2 : (13 : ZMod 256812961) ^ 51362592 = ((245777215 : ℕ) : ZMod 256812961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256812961 - 1) / 571 = 449760 from by norm_num]
      have h2 : (13 : ZMod 256812961) ^ 449760 = ((15232223 : ℕ) : ZMod 256812961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (256812961 - 1) / 937 = 274080 from by norm_num]
      have h2 : (13 : ZMod 256812961) ^ 274080 = ((98888220 : ℕ) : ZMod 256812961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_273559613 : Nat.Prime 273559613 := by
  refine lucas_primality 273559613 (2 : ZMod 273559613) ?_ (fun q hq hd => ?_)
  · rw [show 273559613 - 1 = 273559612 from by norm_num]
    reduce_mod_char
  · have e : 273559613 - 1 = [2 ^ 2, 2389 ^ 1, 28627 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (273559613 - 1) / 2 = 136779806 from by norm_num]
      have h2 : (2 : ZMod 273559613) ^ 136779806 = ((273559612 : ℕ) : ZMod 273559613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (273559613 - 1) / 2389 = 114508 from by norm_num]
      have h2 : (2 : ZMod 273559613) ^ 114508 = ((87188686 : ℕ) : ZMod 273559613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (273559613 - 1) / 28627 = 9556 from by norm_num]
      have h2 : (2 : ZMod 273559613) ^ 9556 = ((143650064 : ℕ) : ZMod 273559613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_308060161 : Nat.Prime 308060161 := by
  refine lucas_primality 308060161 (7 : ZMod 308060161) ?_ (fun q hq hd => ?_)
  · rw [show 308060161 - 1 = 308060160 from by norm_num]
    reduce_mod_char
  · have e : 308060161 - 1 = [2 ^ 13, 3 ^ 1, 5 ^ 1, 23 ^ 1, 109 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (308060161 - 1) / 2 = 154030080 from by norm_num]
      have h2 : (7 : ZMod 308060161) ^ 154030080 = ((308060160 : ℕ) : ZMod 308060161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (308060161 - 1) / 3 = 102686720 from by norm_num]
      have h2 : (7 : ZMod 308060161) ^ 102686720 = ((256688895 : ℕ) : ZMod 308060161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (308060161 - 1) / 5 = 61612032 from by norm_num]
      have h2 : (7 : ZMod 308060161) ^ 61612032 = ((110312359 : ℕ) : ZMod 308060161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (308060161 - 1) / 23 = 13393920 from by norm_num]
      have h2 : (7 : ZMod 308060161) ^ 13393920 = ((153808229 : ℕ) : ZMod 308060161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (308060161 - 1) / 109 = 2826240 from by norm_num]
      have h2 : (7 : ZMod 308060161) ^ 2826240 = ((52004755 : ℕ) : ZMod 308060161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_310918537 : Nat.Prime 310918537 := by
  refine lucas_primality 310918537 (7 : ZMod 310918537) ?_ (fun q hq hd => ?_)
  · rw [show 310918537 - 1 = 310918536 from by norm_num]
    reduce_mod_char
  · have e : 310918537 - 1 = [2 ^ 3, 3 ^ 2, 47 ^ 1, 139 ^ 1, 661 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (310918537 - 1) / 2 = 155459268 from by norm_num]
      have h2 : (7 : ZMod 310918537) ^ 155459268 = ((310918536 : ℕ) : ZMod 310918537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (310918537 - 1) / 3 = 103639512 from by norm_num]
      have h2 : (7 : ZMod 310918537) ^ 103639512 = ((123776326 : ℕ) : ZMod 310918537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (310918537 - 1) / 47 = 6615288 from by norm_num]
      have h2 : (7 : ZMod 310918537) ^ 6615288 = ((100943926 : ℕ) : ZMod 310918537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (310918537 - 1) / 139 = 2236824 from by norm_num]
      have h2 : (7 : ZMod 310918537) ^ 2236824 = ((95336644 : ℕ) : ZMod 310918537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (310918537 - 1) / 661 = 470376 from by norm_num]
      have h2 : (7 : ZMod 310918537) ^ 470376 = ((231138172 : ℕ) : ZMod 310918537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_313368961 : Nat.Prime 313368961 := by
  refine lucas_primality 313368961 (14 : ZMod 313368961) ?_ (fun q hq hd => ?_)
  · rw [show 313368961 - 1 = 313368960 from by norm_num]
    reduce_mod_char
  · have e : 313368961 - 1 = [2 ^ 7, 3 ^ 1, 5 ^ 1, 227 ^ 1, 719 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (313368961 - 1) / 2 = 156684480 from by norm_num]
      have h2 : (14 : ZMod 313368961) ^ 156684480 = ((313368960 : ℕ) : ZMod 313368961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (313368961 - 1) / 3 = 104456320 from by norm_num]
      have h2 : (14 : ZMod 313368961) ^ 104456320 = ((79433308 : ℕ) : ZMod 313368961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (313368961 - 1) / 5 = 62673792 from by norm_num]
      have h2 : (14 : ZMod 313368961) ^ 62673792 = ((273869419 : ℕ) : ZMod 313368961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (313368961 - 1) / 227 = 1380480 from by norm_num]
      have h2 : (14 : ZMod 313368961) ^ 1380480 = ((245535425 : ℕ) : ZMod 313368961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (313368961 - 1) / 719 = 435840 from by norm_num]
      have h2 : (14 : ZMod 313368961) ^ 435840 = ((175053606 : ℕ) : ZMod 313368961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_316638409 : Nat.Prime 316638409 := by
  refine lucas_primality 316638409 (11 : ZMod 316638409) ?_ (fun q hq hd => ?_)
  · rw [show 316638409 - 1 = 316638408 from by norm_num]
    reduce_mod_char
  · have e : 316638409 - 1 = [2 ^ 3, 3 ^ 1, 41 ^ 1, 439 ^ 1, 733 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (316638409 - 1) / 2 = 158319204 from by norm_num]
      have h2 : (11 : ZMod 316638409) ^ 158319204 = ((316638408 : ℕ) : ZMod 316638409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (316638409 - 1) / 3 = 105546136 from by norm_num]
      have h2 : (11 : ZMod 316638409) ^ 105546136 = ((154563682 : ℕ) : ZMod 316638409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (316638409 - 1) / 41 = 7722888 from by norm_num]
      have h2 : (11 : ZMod 316638409) ^ 7722888 = ((128082727 : ℕ) : ZMod 316638409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (316638409 - 1) / 439 = 721272 from by norm_num]
      have h2 : (11 : ZMod 316638409) ^ 721272 = ((236942185 : ℕ) : ZMod 316638409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (316638409 - 1) / 733 = 431976 from by norm_num]
      have h2 : (11 : ZMod 316638409) ^ 431976 = ((301826650 : ℕ) : ZMod 316638409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_323801347 : Nat.Prime 323801347 := by
  refine lucas_primality 323801347 (2 : ZMod 323801347) ?_ (fun q hq hd => ?_)
  · rw [show 323801347 - 1 = 323801346 from by norm_num]
    reduce_mod_char
  · have e : 323801347 - 1 = [2 ^ 1, 3 ^ 1, 11 ^ 1, 17 ^ 1, 131 ^ 1, 2203 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 2 = 161900673 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 161900673 = ((323801346 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 3 = 107933782 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 107933782 = ((119270554 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 11 = 29436486 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 29436486 = ((313475123 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 17 = 19047138 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 19047138 = ((153147416 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 131 = 2471766 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 2471766 = ((255826473 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (323801347 - 1) / 2203 = 146982 from by norm_num]
      have h2 : (2 : ZMod 323801347) ^ 146982 = ((128873312 : ℕ) : ZMod 323801347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_351050873 : Nat.Prime 351050873 := by
  refine lucas_primality 351050873 (3 : ZMod 351050873) ?_ (fun q hq hd => ?_)
  · rw [show 351050873 - 1 = 351050872 from by norm_num]
    reduce_mod_char
  · have e : 351050873 - 1 = [2 ^ 3, 317 ^ 1, 138427 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (351050873 - 1) / 2 = 175525436 from by norm_num]
      have h2 : (3 : ZMod 351050873) ^ 175525436 = ((351050872 : ℕ) : ZMod 351050873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (351050873 - 1) / 317 = 1107416 from by norm_num]
      have h2 : (3 : ZMod 351050873) ^ 1107416 = ((203466877 : ℕ) : ZMod 351050873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (351050873 - 1) / 138427 = 2536 from by norm_num]
      have h2 : (3 : ZMod 351050873) ^ 2536 = ((135112258 : ℕ) : ZMod 351050873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_354265157 : Nat.Prime 354265157 := by
  refine lucas_primality 354265157 (2 : ZMod 354265157) ?_ (fun q hq hd => ?_)
  · rw [show 354265157 - 1 = 354265156 from by norm_num]
    reduce_mod_char
  · have e : 354265157 - 1 = [2 ^ 2, 7 ^ 1, 1091 ^ 1, 11597 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354265157 - 1) / 2 = 177132578 from by norm_num]
      have h2 : (2 : ZMod 354265157) ^ 177132578 = ((354265156 : ℕ) : ZMod 354265157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354265157 - 1) / 7 = 50609308 from by norm_num]
      have h2 : (2 : ZMod 354265157) ^ 50609308 = ((199099039 : ℕ) : ZMod 354265157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354265157 - 1) / 1091 = 324716 from by norm_num]
      have h2 : (2 : ZMod 354265157) ^ 324716 = ((76594730 : ℕ) : ZMod 354265157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354265157 - 1) / 11597 = 30548 from by norm_num]
      have h2 : (2 : ZMod 354265157) ^ 30548 = ((166612905 : ℕ) : ZMod 354265157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_377021929 : Nat.Prime 377021929 := by
  refine lucas_primality 377021929 (13 : ZMod 377021929) ?_ (fun q hq hd => ?_)
  · rw [show 377021929 - 1 = 377021928 from by norm_num]
    reduce_mod_char
  · have e : 377021929 - 1 = [2 ^ 3, 3 ^ 1, 71 ^ 1, 97 ^ 1, 2281 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (377021929 - 1) / 2 = 188510964 from by norm_num]
      have h2 : (13 : ZMod 377021929) ^ 188510964 = ((377021928 : ℕ) : ZMod 377021929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (377021929 - 1) / 3 = 125673976 from by norm_num]
      have h2 : (13 : ZMod 377021929) ^ 125673976 = ((204271437 : ℕ) : ZMod 377021929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (377021929 - 1) / 71 = 5310168 from by norm_num]
      have h2 : (13 : ZMod 377021929) ^ 5310168 = ((320666982 : ℕ) : ZMod 377021929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (377021929 - 1) / 97 = 3886824 from by norm_num]
      have h2 : (13 : ZMod 377021929) ^ 3886824 = ((245646111 : ℕ) : ZMod 377021929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (377021929 - 1) / 2281 = 165288 from by norm_num]
      have h2 : (13 : ZMod 377021929) ^ 165288 = ((315469807 : ℕ) : ZMod 377021929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_388230721 : Nat.Prime 388230721 := by
  refine lucas_primality 388230721 (13 : ZMod 388230721) ?_ (fun q hq hd => ?_)
  · rw [show 388230721 - 1 = 388230720 from by norm_num]
    reduce_mod_char
  · have e : 388230721 - 1 = [2 ^ 6, 3 ^ 1, 5 ^ 1, 283 ^ 1, 1429 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (388230721 - 1) / 2 = 194115360 from by norm_num]
      have h2 : (13 : ZMod 388230721) ^ 194115360 = ((388230720 : ℕ) : ZMod 388230721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (388230721 - 1) / 3 = 129410240 from by norm_num]
      have h2 : (13 : ZMod 388230721) ^ 129410240 = ((368177334 : ℕ) : ZMod 388230721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (388230721 - 1) / 5 = 77646144 from by norm_num]
      have h2 : (13 : ZMod 388230721) ^ 77646144 = ((238242915 : ℕ) : ZMod 388230721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (388230721 - 1) / 283 = 1371840 from by norm_num]
      have h2 : (13 : ZMod 388230721) ^ 1371840 = ((4209887 : ℕ) : ZMod 388230721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (388230721 - 1) / 1429 = 271680 from by norm_num]
      have h2 : (13 : ZMod 388230721) ^ 271680 = ((262779596 : ℕ) : ZMod 388230721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_418912289 : Nat.Prime 418912289 := by
  refine lucas_primality 418912289 (3 : ZMod 418912289) ?_ (fun q hq hd => ?_)
  · rw [show 418912289 - 1 = 418912288 from by norm_num]
    reduce_mod_char
  · have e : 418912289 - 1 = [2 ^ 5, 83 ^ 1, 109 ^ 1, 1447 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (418912289 - 1) / 2 = 209456144 from by norm_num]
      have h2 : (3 : ZMod 418912289) ^ 209456144 = ((418912288 : ℕ) : ZMod 418912289) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (418912289 - 1) / 83 = 5047136 from by norm_num]
      have h2 : (3 : ZMod 418912289) ^ 5047136 = ((324191340 : ℕ) : ZMod 418912289) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (418912289 - 1) / 109 = 3843232 from by norm_num]
      have h2 : (3 : ZMod 418912289) ^ 3843232 = ((271389905 : ℕ) : ZMod 418912289) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (418912289 - 1) / 1447 = 289504 from by norm_num]
      have h2 : (3 : ZMod 418912289) ^ 289504 = ((159949740 : ℕ) : ZMod 418912289) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_423995329 : Nat.Prime 423995329 := by
  refine lucas_primality 423995329 (11 : ZMod 423995329) ?_ (fun q hq hd => ?_)
  · rw [show 423995329 - 1 = 423995328 from by norm_num]
    reduce_mod_char
  · have e : 423995329 - 1 = [2 ^ 6, 3 ^ 2, 659 ^ 1, 1117 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (423995329 - 1) / 2 = 211997664 from by norm_num]
      have h2 : (11 : ZMod 423995329) ^ 211997664 = ((423995328 : ℕ) : ZMod 423995329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (423995329 - 1) / 3 = 141331776 from by norm_num]
      have h2 : (11 : ZMod 423995329) ^ 141331776 = ((331937962 : ℕ) : ZMod 423995329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (423995329 - 1) / 659 = 643392 from by norm_num]
      have h2 : (11 : ZMod 423995329) ^ 643392 = ((42887179 : ℕ) : ZMod 423995329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (423995329 - 1) / 1117 = 379584 from by norm_num]
      have h2 : (11 : ZMod 423995329) ^ 379584 = ((3150256 : ℕ) : ZMod 423995329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_430335317 : Nat.Prime 430335317 := by
  refine lucas_primality 430335317 (2 : ZMod 430335317) ?_ (fun q hq hd => ?_)
  · rw [show 430335317 - 1 = 430335316 from by norm_num]
    reduce_mod_char
  · have e : 430335317 - 1 = [2 ^ 2, 1607 ^ 1, 66947 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (430335317 - 1) / 2 = 215167658 from by norm_num]
      have h2 : (2 : ZMod 430335317) ^ 215167658 = ((430335316 : ℕ) : ZMod 430335317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (430335317 - 1) / 1607 = 267788 from by norm_num]
      have h2 : (2 : ZMod 430335317) ^ 267788 = ((160523881 : ℕ) : ZMod 430335317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (430335317 - 1) / 66947 = 6428 from by norm_num]
      have h2 : (2 : ZMod 430335317) ^ 6428 = ((201825568 : ℕ) : ZMod 430335317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_465006637 : Nat.Prime 465006637 := by
  refine lucas_primality 465006637 (2 : ZMod 465006637) ?_ (fun q hq hd => ?_)
  · rw [show 465006637 - 1 = 465006636 from by norm_num]
    reduce_mod_char
  · have e : 465006637 - 1 = [2 ^ 2, 3 ^ 3, 1471 ^ 1, 2927 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (465006637 - 1) / 2 = 232503318 from by norm_num]
      have h2 : (2 : ZMod 465006637) ^ 232503318 = ((465006636 : ℕ) : ZMod 465006637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (465006637 - 1) / 3 = 155002212 from by norm_num]
      have h2 : (2 : ZMod 465006637) ^ 155002212 = ((243075838 : ℕ) : ZMod 465006637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (465006637 - 1) / 1471 = 316116 from by norm_num]
      have h2 : (2 : ZMod 465006637) ^ 316116 = ((422334356 : ℕ) : ZMod 465006637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (465006637 - 1) / 2927 = 158868 from by norm_num]
      have h2 : (2 : ZMod 465006637) ^ 158868 = ((18429172 : ℕ) : ZMod 465006637) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_495760241 : Nat.Prime 495760241 := by
  refine lucas_primality 495760241 (3 : ZMod 495760241) ?_ (fun q hq hd => ?_)
  · rw [show 495760241 - 1 = 495760240 from by norm_num]
    reduce_mod_char
  · have e : 495760241 - 1 = [2 ^ 4, 5 ^ 1, 2251 ^ 1, 2753 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (495760241 - 1) / 2 = 247880120 from by norm_num]
      have h2 : (3 : ZMod 495760241) ^ 247880120 = ((495760240 : ℕ) : ZMod 495760241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (495760241 - 1) / 5 = 99152048 from by norm_num]
      have h2 : (3 : ZMod 495760241) ^ 99152048 = ((447319851 : ℕ) : ZMod 495760241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (495760241 - 1) / 2251 = 220240 from by norm_num]
      have h2 : (3 : ZMod 495760241) ^ 220240 = ((339189596 : ℕ) : ZMod 495760241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (495760241 - 1) / 2753 = 180080 from by norm_num]
      have h2 : (3 : ZMod 495760241) ^ 180080 = ((358000644 : ℕ) : ZMod 495760241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_563717333 : Nat.Prime 563717333 := by
  refine lucas_primality 563717333 (2 : ZMod 563717333) ?_ (fun q hq hd => ?_)
  · rw [show 563717333 - 1 = 563717332 from by norm_num]
    reduce_mod_char
  · have e : 563717333 - 1 = [2 ^ 2, 1871 ^ 1, 75323 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (563717333 - 1) / 2 = 281858666 from by norm_num]
      have h2 : (2 : ZMod 563717333) ^ 281858666 = ((563717332 : ℕ) : ZMod 563717333) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (563717333 - 1) / 1871 = 301292 from by norm_num]
      have h2 : (2 : ZMod 563717333) ^ 301292 = ((558230543 : ℕ) : ZMod 563717333) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (563717333 - 1) / 75323 = 7484 from by norm_num]
      have h2 : (2 : ZMod 563717333) ^ 7484 = ((217604191 : ℕ) : ZMod 563717333) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_647602693 : Nat.Prime 647602693 := by
  refine lucas_primality 647602693 (2 : ZMod 647602693) ?_ (fun q hq hd => ?_)
  · rw [show 647602693 - 1 = 647602692 from by norm_num]
    reduce_mod_char
  · have e : 647602693 - 1 = [2 ^ 2, 3 ^ 1, 11 ^ 1, 17 ^ 1, 131 ^ 1, 2203 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 2 = 323801346 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 323801346 = ((647602692 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 3 = 215867564 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 215867564 = ((244924256 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 11 = 58872972 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 58872972 = ((319696577 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 17 = 38094276 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 38094276 = ((632565071 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 131 = 4943532 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 4943532 = ((556864602 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (647602693 - 1) / 2203 = 293964 from by norm_num]
      have h2 : (2 : ZMod 647602693) ^ 293964 = ((295835360 : ℕ) : ZMod 647602693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_687838213 : Nat.Prime 687838213 := by
  refine lucas_primality 687838213 (11 : ZMod 687838213) ?_ (fun q hq hd => ?_)
  · rw [show 687838213 - 1 = 687838212 from by norm_num]
    reduce_mod_char
  · have e : 687838213 - 1 = [2 ^ 2, 3 ^ 2, 2003 ^ 1, 9539 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (687838213 - 1) / 2 = 343919106 from by norm_num]
      have h2 : (11 : ZMod 687838213) ^ 343919106 = ((687838212 : ℕ) : ZMod 687838213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (687838213 - 1) / 3 = 229279404 from by norm_num]
      have h2 : (11 : ZMod 687838213) ^ 229279404 = ((631043991 : ℕ) : ZMod 687838213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (687838213 - 1) / 2003 = 343404 from by norm_num]
      have h2 : (11 : ZMod 687838213) ^ 343404 = ((113712526 : ℕ) : ZMod 687838213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (687838213 - 1) / 9539 = 72108 from by norm_num]
      have h2 : (11 : ZMod 687838213) ^ 72108 = ((620738571 : ℕ) : ZMod 687838213) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_753939521 : Nat.Prime 753939521 := by
  refine lucas_primality 753939521 (3 : ZMod 753939521) ?_ (fun q hq hd => ?_)
  · rw [show 753939521 - 1 = 753939520 from by norm_num]
    reduce_mod_char
  · have e : 753939521 - 1 = [2 ^ 6, 5 ^ 1, 701 ^ 1, 3361 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (753939521 - 1) / 2 = 376969760 from by norm_num]
      have h2 : (3 : ZMod 753939521) ^ 376969760 = ((753939520 : ℕ) : ZMod 753939521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (753939521 - 1) / 5 = 150787904 from by norm_num]
      have h2 : (3 : ZMod 753939521) ^ 150787904 = ((519843405 : ℕ) : ZMod 753939521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (753939521 - 1) / 701 = 1075520 from by norm_num]
      have h2 : (3 : ZMod 753939521) ^ 1075520 = ((52754821 : ℕ) : ZMod 753939521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (753939521 - 1) / 3361 = 224320 from by norm_num]
      have h2 : (3 : ZMod 753939521) ^ 224320 = ((366814233 : ℕ) : ZMod 753939521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_816139453 : Nat.Prime 816139453 := by
  refine lucas_primality 816139453 (7 : ZMod 816139453) ?_ (fun q hq hd => ?_)
  · rw [show 816139453 - 1 = 816139452 from by norm_num]
    reduce_mod_char
  · have e : 816139453 - 1 = [2 ^ 2, 3 ^ 1, 19 ^ 1, 23 ^ 1, 103 ^ 1, 1511 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 2 = 408069726 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 408069726 = ((816139452 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 3 = 272046484 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 272046484 = ((627570032 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 19 = 42954708 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 42954708 = ((411576764 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 23 = 35484324 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 35484324 = ((260947079 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 103 = 7923684 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 7923684 = ((530304877 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (816139453 - 1) / 1511 = 540132 from by norm_num]
      have h2 : (7 : ZMod 816139453) ^ 540132 = ((588847483 : ℕ) : ZMod 816139453) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_910352969 : Nat.Prime 910352969 := by
  refine lucas_primality 910352969 (3 : ZMod 910352969) ?_ (fun q hq hd => ?_)
  · rw [show 910352969 - 1 = 910352968 from by norm_num]
    reduce_mod_char
  · have e : 910352969 - 1 = [2 ^ 3, 7 ^ 2, 977 ^ 1, 2377 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (910352969 - 1) / 2 = 455176484 from by norm_num]
      have h2 : (3 : ZMod 910352969) ^ 455176484 = ((910352968 : ℕ) : ZMod 910352969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (910352969 - 1) / 7 = 130050424 from by norm_num]
      have h2 : (3 : ZMod 910352969) ^ 130050424 = ((1714760 : ℕ) : ZMod 910352969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (910352969 - 1) / 977 = 931784 from by norm_num]
      have h2 : (3 : ZMod 910352969) ^ 931784 = ((678491210 : ℕ) : ZMod 910352969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (910352969 - 1) / 2377 = 382984 from by norm_num]
      have h2 : (3 : ZMod 910352969) ^ 382984 = ((142665786 : ℕ) : ZMod 910352969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_913066937 : Nat.Prime 913066937 := by
  refine lucas_primality 913066937 (3 : ZMod 913066937) ?_ (fun q hq hd => ?_)
  · rw [show 913066937 - 1 = 913066936 from by norm_num]
    reduce_mod_char
  · have e : 913066937 - 1 = [2 ^ 3, 919 ^ 1, 124193 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (913066937 - 1) / 2 = 456533468 from by norm_num]
      have h2 : (3 : ZMod 913066937) ^ 456533468 = ((913066936 : ℕ) : ZMod 913066937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (913066937 - 1) / 919 = 993544 from by norm_num]
      have h2 : (3 : ZMod 913066937) ^ 993544 = ((212969128 : ℕ) : ZMod 913066937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (913066937 - 1) / 124193 = 7352 from by norm_num]
      have h2 : (3 : ZMod 913066937) ^ 7352 = ((595059523 : ℕ) : ZMod 913066937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem lp_960511649 : Nat.Prime 960511649 := by
  refine lucas_primality 960511649 (3 : ZMod 960511649) ?_ (fun q hq hd => ?_)
  · rw [show 960511649 - 1 = 960511648 from by norm_num]
    reduce_mod_char
  · have e : 960511649 - 1 = [2 ^ 5, 23 ^ 3, 2467 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (960511649 - 1) / 2 = 480255824 from by norm_num]
      have h2 : (3 : ZMod 960511649) ^ 480255824 = ((960511648 : ℕ) : ZMod 960511649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (960511649 - 1) / 23 = 41761376 from by norm_num]
      have h2 : (3 : ZMod 960511649) ^ 41761376 = ((201693071 : ℕ) : ZMod 960511649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (960511649 - 1) / 2467 = 389344 from by norm_num]
      have h2 : (3 : ZMod 960511649) ^ 389344 = ((182926671 : ℕ) : ZMod 960511649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

-- e is no odd multiple of 512.
theorem w5_c512 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    e % (2 * 512) ≠ 512 := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro h
  have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 512) h  -- d = 512: 3^2 | 19457+1
  rw [show (5:ℕ) ^ 512 = (5 ^ 200) ^ 2 * 5 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 112 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
  have g19457 : 19457 ∈ P := S7 19457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19457 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19457 g19457 (by norm_num)

theorem w5_v1_0 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 298) h  -- d = 298: 7 | 13+1, 244957+1
    rw [show (5:ℕ) ^ 298 = (5 ^ 200) ^ 1 * 5 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 98 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g244957 : 244957 ∈ P := S7 244957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 244957 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 244957 g244957 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 302) h  -- d = 302: 7 | 13+1, 7853+1
    rw [show (5:ℕ) ^ 302 = (5 ^ 200) ^ 1 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g7853 : 7853 ∈ P := S7 7853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7853 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 7853 g7853 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 314) h  -- d = 314: 7 | 13+1, 15980089+1
    rw [show (5:ℕ) ^ 314 = (5 ^ 200) ^ 1 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g15980089 : 15980089 ∈ P := S7 15980089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15980089 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 15980089 g15980089 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 326) h  -- d = 326: 3^2 | 2609+1
    rw [show (5:ℕ) ^ 326 = (5 ^ 200) ^ 1 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2609 : 2609 ∈ P := S7 2609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2609 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2609 g2609 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 346) h  -- d = 346: 13 | 5^346+1, 3379037+1
    rw [show (5:ℕ) ^ 346 = (5 ^ 200) ^ 1 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3379037 : 3379037 ∈ P := S7 3379037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3379037 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 3379037 g3379037 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 362) h  -- d = 362: 3 | 2533277+1, 83+1
    rw [show (5:ℕ) ^ 362 = (5 ^ 200) ^ 1 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2533277 : 2533277 ∈ P := S7 2533277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2533277 (by norm_num))
    have g154213 : 154213 ∈ P := S7 154213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 154213 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 154213 g154213 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2533277 g2533277 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 382) h  -- d = 382: 3^2 | 1053557+1
    rw [show (5:ℕ) ^ 382 = (5 ^ 200) ^ 1 * 5 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 182 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1053557 : 1053557 ∈ P := S7 1053557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1053557 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1053557 g1053557 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 386) h  -- d = 386: 3^2 | 773+1
    rw [show (5:ℕ) ^ 386 = (5 ^ 200) ^ 1 * 5 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 186 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g773 : 773 ∈ P := S7 773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 773 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 773 g773 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 394) h  -- d = 394: 7 | 13+1, 52009+1
    rw [show (5:ℕ) ^ 394 = (5 ^ 200) ^ 1 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g52009 : 52009 ∈ P := S7 52009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52009 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 52009 g52009 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 398) h  -- d = 398: 7 | 13+1, 797+1
    rw [show (5:ℕ) ^ 398 = (5 ^ 200) ^ 1 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g797 : 797 ∈ P := S7 797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 797 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 797 g797 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 454) h  -- d = 454: 3^2 | 53+1
    rw [show (5:ℕ) ^ 454 = (5 ^ 200) ^ 2 * 5 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 54 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g27241 : 27241 ∈ P := S7 27241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27241 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 27241 g27241 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 482) h  -- d = 482: 7 | 13+1, 14461+1
    rw [show (5:ℕ) ^ 482 = (5 ^ 200) ^ 2 * 5 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 82 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g28921 : 28921 ∈ P := S7 28921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28921 (by norm_num))
    have g14461 : 14461 ∈ P := S1 14461 (by norm_num) (by norm_num) (hnz (by norm_num)) 28921 g28921 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 14461 g14461 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 502) h  -- d = 502: 13 | 5^502+1, 2448757+1
    rw [show (5:ℕ) ^ 502 = (5 ^ 200) ^ 2 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2448757 : 2448757 ∈ P := S7 2448757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2448757 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 2448757 g2448757 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 526) h  -- d = 526: 3^2 | 24978689+1
    rw [show (5:ℕ) ^ 526 = (5 ^ 200) ^ 2 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24978689 : 24978689 ∈ P := S7 24978689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24978689 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 24978689 g24978689 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 538) h  -- d = 538: 3^2 | 721997+1
    rw [show (5:ℕ) ^ 538 = (5 ^ 200) ^ 2 * 5 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 138 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g721997 : 721997 ∈ P := S7 721997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 721997 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 721997 g721997 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 542) h  -- d = 542: 3^2 | 2411+1
    rw [show (5:ℕ) ^ 542 = (5 ^ 200) ^ 2 * 5 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 142 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g139837 : 139837 ∈ P := S7 139837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139837 (by norm_num))
    have g2411 : 2411 ∈ P := S1 2411 (by norm_num) (by norm_num) (hnz (by norm_num)) 139837 g139837 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2411 g2411 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 554) h  -- d = 554: 3 | 39443693+1, 23+1
    rw [show (5:ℕ) ^ 554 = (5 ^ 200) ^ 2 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g39443693 : 39443693 ∈ P := S7 39443693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39443693 (by norm_num))
    have g27662329 : 27662329 ∈ P := S7 27662329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27662329 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 27662329 g27662329 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 39443693 g39443693 23 g23 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 562) h  -- d = 562: 7 | 13+1, 3001081+1
    rw [show (5:ℕ) ^ 562 = (5 ^ 200) ^ 2 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g3001081 : 3001081 ∈ P := S7 3001081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3001081 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3001081 g3001081 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 586) h  -- d = 586: 3 | 599+1, 23981+1
    rw [show (5:ℕ) ^ 586 = (5 ^ 200) ^ 2 * 5 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 186 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g28729237 : 28729237 ∈ P := S7 28729237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28729237 (by norm_num))
    have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 28729237 g28729237 (by norm_num)
    have g23981 : 23981 ∈ P := S1 23981 (by norm_num) (by norm_num) (hnz (by norm_num)) 28729237 g28729237 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 23981 g23981 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 614) h  -- d = 614: 3 | 21817877+1, 83+1
    rw [show (5:ℕ) ^ 614 = (5 ^ 200) ^ 3 * 5 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 14 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g21817877 : 21817877 ∈ P := S7 21817877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21817877 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 21817877 g21817877 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 21817877 g21817877 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 622) h  -- d = 622: 3^2 | 446597+1
    rw [show (5:ℕ) ^ 622 = (5 ^ 200) ^ 3 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g446597 : 446597 ∈ P := S7 446597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 446597 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 446597 g446597 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 626) h  -- d = 626: 3^2 | 17+1
    rw [show (5:ℕ) ^ 626 = (5 ^ 200) ^ 3 * 5 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 26 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g75382921 : 75382921 ∈ P := S7 75382921 lp_75382921 (by norm_num) (hnz (by norm_num)) (R 75382921 (by norm_num))
    have g240073 : 240073 ∈ P := S1 240073 (by norm_num) (by norm_num) (hnz (by norm_num)) 75382921 g75382921 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 240073 g240073 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 634) h  -- d = 634: 7 | 13+1, 307+1
    rw [show (5:ℕ) ^ 634 = (5 ^ 200) ^ 3 * 5 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 34 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g147089 : 147089 ∈ P := S7 147089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 147089 (by norm_num))
    have g4903 : 4903 ∈ P := S1 4903 (by norm_num) (by norm_num) (hnz (by norm_num)) 147089 g147089 (by norm_num)
    have g613 : 613 ∈ P := S1 613 (by norm_num) (by norm_num) (hnz (by norm_num)) 4903 g4903 (by norm_num)
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 613 g613 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 307 g307 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 662) h  -- d = 662: 3 | 13241+1, 29129+1
    rw [show (5:ℕ) ^ 662 = (5 ^ 200) ^ 3 * 5 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 62 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13241 : 13241 ∈ P := S7 13241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13241 (by norm_num))
    have g29129 : 29129 ∈ P := S7 29129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29129 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13241 g13241 29129 g29129 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 694) h  -- d = 694: 3^2 | 27843281+1
    rw [show (5:ℕ) ^ 694 = (5 ^ 200) ^ 3 * 5 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 94 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g27843281 : 27843281 ∈ P := S7 27843281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27843281 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27843281 g27843281 (by norm_num)

theorem w5_v1_1 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 734) h  -- d = 734: 19^2 | 44041+1
    rw [show (5:ℕ) ^ 734 = (5 ^ 200) ^ 3 * 5 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 134 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g44041 : 44041 ∈ P := S7 44041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44041 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 44041 g44041 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 746) h  -- d = 746: 3^2 | 1493+1
    rw [show (5:ℕ) ^ 746 = (5 ^ 200) ^ 3 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1493 : 1493 ∈ P := S7 1493 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1493 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1493 g1493 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 758) h  -- d = 758: 17^2 | 577+1
    rw [show (5:ℕ) ^ 758 = (5 ^ 200) ^ 3 * 5 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 158 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g77317 : 77317 ∈ P := S7 77317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77317 (by norm_num))
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 77317 g77317 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 766) h  -- d = 766: 7^2 | 97+1
    rw [show (5:ℕ) ^ 766 = (5 ^ 200) ^ 3 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g92462329 : 92462329 ∈ P := S7 92462329 lp_92462329 (by norm_num) (hnz (by norm_num)) (R 92462329 (by norm_num))
    have g9246233 : 9246233 ∈ P := S1 9246233 (by norm_num) (by norm_num) (hnz (by norm_num)) 92462329 g92462329 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 9246233 g9246233 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 778) h  -- d = 778: 7 | 13+1, 42013+1
    rw [show (5:ℕ) ^ 778 = (5 ^ 200) ^ 3 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g42013 : 42013 ∈ P := S7 42013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42013 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 42013 g42013 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 794) h  -- d = 794: 3^2 | 1151+1
    rw [show (5:ℕ) ^ 794 = (5 ^ 200) ^ 3 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4111333 : 4111333 ∈ P := S7 4111333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4111333 (by norm_num))
    have g108193 : 108193 ∈ P := S1 108193 (by norm_num) (by norm_num) (hnz (by norm_num)) 4111333 g4111333 (by norm_num)
    have g1151 : 1151 ∈ P := S1 1151 (by norm_num) (by norm_num) (hnz (by norm_num)) 108193 g108193 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1151 g1151 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 802) h  -- d = 802: 3^2 | 388169+1
    rw [show (5:ℕ) ^ 802 = (5 ^ 200) ^ 4 * 5 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 2 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g388169 : 388169 ∈ P := S7 388169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 388169 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 388169 g388169 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 818) h  -- d = 818: 3^2 | 1637+1
    rw [show (5:ℕ) ^ 818 = (5 ^ 200) ^ 4 * 5 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 18 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1637 : 1637 ∈ P := S7 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1637 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 838) h  -- d = 838: 3^2 | 65628809+1
    rw [show (5:ℕ) ^ 838 = (5 ^ 200) ^ 4 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g65628809 : 65628809 ∈ P := S7 65628809 lp_65628809 (by norm_num) (hnz (by norm_num)) (R 65628809 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 65628809 g65628809 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 866) h  -- d = 866: 17^2 | 1733+1
    rw [show (5:ℕ) ^ 866 = (5 ^ 200) ^ 4 * 5 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 66 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1733 : 1733 ∈ P := S7 1733 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1733 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1733 g1733 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 878) h  -- d = 878: 3 | 11+1, 149+1
    rw [show (5:ℕ) ^ 878 = (5 ^ 200) ^ 4 * 5 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 78 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g316638409 : 316638409 ∈ P := S7 316638409 lp_316638409 (by norm_num) (hnz (by norm_num)) (R 316638409 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 316638409 g316638409 (by norm_num)
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 316638409 g316638409 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 149 g149 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 886) h  -- d = 886: 3^2 | 827+1
    rw [show (5:ℕ) ^ 886 = (5 ^ 200) ^ 4 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24809 : 24809 ∈ P := S7 24809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24809 (by norm_num))
    have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 24809 g24809 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 827 g827 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 898) h  -- d = 898: 3^2 | 269+1
    rw [show (5:ℕ) ^ 898 = (5 ^ 200) ^ 4 * 5 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 98 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g844121 : 844121 ∈ P := S7 844121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 844121 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 844121 g844121 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 914) h  -- d = 914: 7 | 13+1, 96682921+1
    rw [show (5:ℕ) ^ 914 = (5 ^ 200) ^ 4 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g96682921 : 96682921 ∈ P := S7 96682921 lp_96682921 (by norm_num) (hnz (by norm_num)) (R 96682921 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 96682921 g96682921 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 922) h  -- d = 922: 3^2 | 89+1
    rw [show (5:ℕ) ^ 922 = (5 ^ 200) ^ 4 * 5 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 122 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g107542081 : 107542081 ∈ P := S7 107542081 lp_107542081 (by norm_num) (hnz (by norm_num)) (R 107542081 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 107542081 g107542081 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 926) h  -- d = 926: 13^2 | 337+1
    rw [show (5:ℕ) ^ 926 = (5 ^ 200) ^ 4 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g246317 : 246317 ∈ P := S7 246317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 246317 (by norm_num))
    have g673 : 673 ∈ P := S1 673 (by norm_num) (by norm_num) (hnz (by norm_num)) 246317 g246317 (by norm_num)
    have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 673 g673 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 934) h  -- d = 934: 3^2 | 765881+1
    rw [show (5:ℕ) ^ 934 = (5 ^ 200) ^ 4 * 5 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 134 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g765881 : 765881 ∈ P := S7 765881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 765881 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 765881 g765881 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 958) h  -- d = 958: 3 | 5705849+1, 38039+1
    rw [show (5:ℕ) ^ 958 = (5 ^ 200) ^ 4 * 5 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 158 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5705849 : 5705849 ∈ P := S7 5705849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5705849 (by norm_num))
    have g38039 : 38039 ∈ P := S1 38039 (by norm_num) (by norm_num) (hnz (by norm_num)) 5705849 g5705849 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5705849 g5705849 38039 g38039 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 974) h  -- d = 974: 3 | 37013+1, 29+1
    rw [show (5:ℕ) ^ 974 = (5 ^ 200) ^ 4 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g37013 : 37013 ∈ P := S7 37013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37013 (by norm_num))
    have g1162957 : 1162957 ∈ P := S7 1162957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1162957 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1162957 g1162957 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37013 g37013 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 982) h  -- d = 982: 3 | 3929+1, 131+1
    rw [show (5:ℕ) ^ 982 = (5 ^ 200) ^ 4 * 5 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 182 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3929 : 3929 ∈ P := S7 3929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3929 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 3929 g3929 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3929 g3929 131 g131 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 998) h  -- d = 998: 3^2 | 1997+1
    rw [show (5:ℕ) ^ 998 = (5 ^ 200) ^ 4 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1997 : 1997 ∈ P := S7 1997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1997 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1997 g1997 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1006) h  -- d = 1006: 7^2 | 162973+1
    rw [show (5:ℕ) ^ 1006 = (5 ^ 200) ^ 5 * 5 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 6 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g162973 : 162973 ∈ P := S7 162973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 162973 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 162973 g162973 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1094) h  -- d = 1094: 7 | 13+1, 894893+1
    rw [show (5:ℕ) ^ 1094 = (5 ^ 200) ^ 5 * 5 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 94 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g894893 : 894893 ∈ P := S7 894893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 894893 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 894893 g894893 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1138) h  -- d = 1138: 13 | 5^1138+1, 2362489+1
    rw [show (5:ℕ) ^ 1138 = (5 ^ 200) ^ 5 * 5 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 138 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2362489 : 2362489 ∈ P := S7 2362489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2362489 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 2362489 g2362489 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1154) h  -- d = 1154: 3^2 | 17+1
    rw [show (5:ℕ) ^ 1154 = (5 ^ 200) ^ 5 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g43853 : 43853 ∈ P := S7 43853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43853 (by norm_num))
    have g7309 : 7309 ∈ P := S1 7309 (by norm_num) (by norm_num) (hnz (by norm_num)) 43853 g43853 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 7309 g7309 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

theorem w5_v1_2 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1198) h  -- d = 1198: 3^2 | 71+1
    rw [show (5:ℕ) ^ 1198 = (5 ^ 200) ^ 5 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g20943437 : 20943437 ∈ P := S7 20943437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20943437 (by norm_num))
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 20943437 g20943437 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1238) h  -- d = 1238: 7 | 13+1, 2477+1
    rw [show (5:ℕ) ^ 1238 = (5 ^ 200) ^ 6 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g2477 : 2477 ∈ P := S7 2477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2477 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2477 g2477 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1262) h  -- d = 1262: 3^2 | 8301437+1
    rw [show (5:ℕ) ^ 1262 = (5 ^ 200) ^ 6 * 5 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 62 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8301437 : 8301437 ∈ P := S7 8301437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8301437 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8301437 g8301437 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1286) h  -- d = 1286: 7^2 | 2656877+1
    rw [show (5:ℕ) ^ 1286 = (5 ^ 200) ^ 6 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2656877 : 2656877 ∈ P := S7 2656877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2656877 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2656877 g2656877 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1306) h  -- d = 1306: 3 | 1705637+1, 82729877+1
    rw [show (5:ℕ) ^ 1306 = (5 ^ 200) ^ 6 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1705637 : 1705637 ∈ P := S7 1705637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1705637 (by norm_num))
    have g82729877 : 82729877 ∈ P := S7 82729877 lp_82729877 (by norm_num) (hnz (by norm_num)) (R 82729877 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1705637 g1705637 82729877 g82729877 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1318) h  -- d = 1318: 3 | 11+1, 1091+1
    rw [show (5:ℕ) ^ 1318 = (5 ^ 200) ^ 6 * 5 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 118 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g423995329 : 423995329 ∈ P := S7 423995329 lp_423995329 (by norm_num) (hnz (by norm_num)) (R 423995329 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 423995329 g423995329 (by norm_num)
    have g1091 : 1091 ∈ P := S1 1091 (by norm_num) (by norm_num) (hnz (by norm_num)) 423995329 g423995329 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 1091 g1091 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1322) h  -- d = 1322: 3^2 | 17+1
    rw [show (5:ℕ) ^ 1322 = (5 ^ 200) ^ 6 * 5 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 122 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12035489 : 12035489 ∈ P := S7 12035489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12035489 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 12035489 g12035489 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1346) h  -- d = 1346: 3^2 | 449+1
    rw [show (5:ℕ) ^ 1346 = (5 ^ 200) ^ 6 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2693 : 2693 ∈ P := S7 2693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2693 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2693 g2693 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1354) h  -- d = 1354: 7 | 13+1, 24373+1
    rw [show (5:ℕ) ^ 1354 = (5 ^ 200) ^ 6 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g24373 : 24373 ∈ P := S7 24373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24373 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 24373 g24373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1382) h  -- d = 1382: 13 | 5^1382+1, 8293+1
    rw [show (5:ℕ) ^ 1382 = (5 ^ 200) ^ 6 * 5 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 182 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8293 : 8293 ∈ P := S7 8293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8293 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 8293 g8293 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1418) h  -- d = 1418: 3 | 2837+1, 11+1
    rw [show (5:ℕ) ^ 1418 = (5 ^ 200) ^ 7 * 5 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 18 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2837 : 2837 ∈ P := S7 2837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2837 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837 g2837 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837 g2837 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1438) h  -- d = 1438: 3^2 | 61469+1
    rw [show (5:ℕ) ^ 1438 = (5 ^ 200) ^ 7 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g313368961 : 313368961 ∈ P := S7 313368961 lp_313368961 (by norm_num) (hnz (by norm_num)) (R 313368961 (by norm_num))
    have g61469 : 61469 ∈ P := S1 61469 (by norm_num) (by norm_num) (hnz (by norm_num)) 313368961 g313368961 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 61469 g61469 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1478) h  -- d = 1478: 3^2 | 17+1
    rw [show (5:ℕ) ^ 1478 = (5 ^ 200) ^ 7 * 5 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 78 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2957 : 2957 ∈ P := S7 2957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2957 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2957 g2957 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1486) h  -- d = 1486: 3^2 | 89+1
    rw [show (5:ℕ) ^ 1486 = (5 ^ 200) ^ 7 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g891601 : 891601 ∈ P := S7 891601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 891601 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 891601 g891601 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1514) h  -- d = 1514: 3 | 23+1, 26003+1
    rw [show (5:ℕ) ^ 1514 = (5 ^ 200) ^ 7 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g18169 : 18169 ∈ P := S7 18169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18169 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 18169 g18169 (by norm_num)
    have g2080237 : 2080237 ∈ P := S7 2080237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2080237 (by norm_num))
    have g1040119 : 1040119 ∈ P := S1 1040119 (by norm_num) (by norm_num) (hnz (by norm_num)) 2080237 g2080237 (by norm_num)
    have g26003 : 26003 ∈ P := S1 26003 (by norm_num) (by norm_num) (hnz (by norm_num)) 1040119 g1040119 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 26003 g26003 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1522) h  -- d = 1522: 13 | 5^1522+1, 571+1
    rw [show (5:ℕ) ^ 1522 = (5 ^ 200) ^ 7 * 5 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 122 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9133 : 9133 ∈ P := S7 9133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9133 (by norm_num))
    have g4567 : 4567 ∈ P := S1 4567 (by norm_num) (by norm_num) (hnz (by norm_num)) 9133 g9133 (by norm_num)
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 4567 g4567 (by norm_num)
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 571 g571 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1574) h  -- d = 1574: 3 | 22037+1, 11+1
    rw [show (5:ℕ) ^ 1574 = (5 ^ 200) ^ 7 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g22037 : 22037 ∈ P := S7 22037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22037 (by norm_num))
    have g3673 : 3673 ∈ P := S1 3673 (by norm_num) (by norm_num) (hnz (by norm_num)) 22037 g22037 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3673 g3673 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22037 g22037 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1618) h  -- d = 1618: 3^2 | 863+1
    rw [show (5:ℕ) ^ 1618 = (5 ^ 200) ^ 8 * 5 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 18 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g25889 : 25889 ∈ P := S7 25889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25889 (by norm_num))
    have g863 : 863 ∈ P := S1 863 (by norm_num) (by norm_num) (hnz (by norm_num)) 25889 g25889 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 863 g863 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1658) h  -- d = 1658: 3^2 | 17+1
    rw [show (5:ℕ) ^ 1658 = (5 ^ 200) ^ 8 * 5 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 58 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g32563121 : 32563121 ∈ P := S7 32563121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32563121 (by norm_num))
    have g8941 : 8941 ∈ P := S1 8941 (by norm_num) (by norm_num) (hnz (by norm_num)) 32563121 g32563121 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 8941 g8941 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1706) h  -- d = 1706: 3 | 3413+1, 569+1
    rw [show (5:ℕ) ^ 1706 = (5 ^ 200) ^ 8 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3413 : 3413 ∈ P := S7 3413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3413 (by norm_num))
    have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 3413 g3413 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3413 g3413 569 g569 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1714) h  -- d = 1714: 3^2 | 3246317+1
    rw [show (5:ℕ) ^ 1714 = (5 ^ 200) ^ 8 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3246317 : 3246317 ∈ P := S7 3246317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3246317 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3246317 g3246317 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1718) h  -- d = 1718: 7 | 13+1, 769+1
    rw [show (5:ℕ) ^ 1718 = (5 ^ 200) ^ 8 * 5 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 118 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g5123077 : 5123077 ∈ P := S7 5123077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5123077 (by norm_num))
    have g769 : 769 ∈ P := S1 769 (by norm_num) (by norm_num) (hnz (by norm_num)) 5123077 g5123077 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 769 g769 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1726) h  -- d = 1726: 3^2 | 53+1
    rw [show (5:ℕ) ^ 1726 = (5 ^ 200) ^ 8 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g103561 : 103561 ∈ P := S7 103561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103561 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 103561 g103561 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1754) h  -- d = 1754: 3 | 29+1, 191+1
    rw [show (5:ℕ) ^ 1754 = (5 ^ 200) ^ 8 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g210481 : 210481 ∈ P := S7 210481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 210481 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 210481 g210481 (by norm_num)
    have g191 : 191 ∈ P := S1 191 (by norm_num) (by norm_num) (hnz (by norm_num)) 210481 g210481 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 191 g191 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1774) h  -- d = 1774: 3^2 | 60317+1
    rw [show (5:ℕ) ^ 1774 = (5 ^ 200) ^ 8 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g60317 : 60317 ∈ P := S7 60317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 60317 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 60317 g60317 (by norm_num)

theorem w5_v1_3 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1822) h  -- d = 1822: 3^2 | 2234501+1
    rw [show (5:ℕ) ^ 1822 = (5 ^ 200) ^ 9 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g22345009 : 22345009 ∈ P := S7 22345009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22345009 (by norm_num))
    have g2234501 : 2234501 ∈ P := S1 2234501 (by norm_num) (by norm_num) (hnz (by norm_num)) 22345009 g22345009 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2234501 g2234501 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1838) h  -- d = 1838: 7 | 13+1, 738877+1
    rw [show (5:ℕ) ^ 1838 = (5 ^ 200) ^ 9 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g738877 : 738877 ∈ P := S7 738877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 738877 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 738877 g738877 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1966) h  -- d = 1966: 3 | 11+1, 2423+1
    rw [show (5:ℕ) ^ 1966 = (5 ^ 200) ^ 9 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4211173 : 4211173 ∈ P := S7 4211173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4211173 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211173 g4211173 (by norm_num)
    have g2423 : 2423 ∈ P := S1 2423 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211173 g4211173 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 2423 g2423 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1994) h  -- d = 1994: 3^2 | 27917+1
    rw [show (5:ℕ) ^ 1994 = (5 ^ 200) ^ 9 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g27917 : 27917 ∈ P := S7 27917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27917 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27917 g27917 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2018) h  -- d = 2018: 7 | 13+1, 605401+1
    rw [show (5:ℕ) ^ 2018 = (5 ^ 200) ^ 10 * 5 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 18 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g605401 : 605401 ∈ P := S7 605401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 605401 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 605401 g605401 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2026) h  -- d = 2026: 3^2 | 7216613+1
    rw [show (5:ℕ) ^ 2026 = (5 ^ 200) ^ 10 * 5 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 26 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7216613 : 7216613 ∈ P := S7 7216613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7216613 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7216613 g7216613 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2038) h  -- d = 2038: 11^2 | 207877+1
    rw [show (5:ℕ) ^ 2038 = (5 ^ 200) ^ 10 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g207877 : 207877 ∈ P := S7 207877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 207877 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 207877 g207877 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2042) h  -- d = 2042: 7 | 13+1, 11937533+1
    rw [show (5:ℕ) ^ 2042 = (5 ^ 200) ^ 10 * 5 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 42 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g11937533 : 11937533 ∈ P := S7 11937533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11937533 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 11937533 g11937533 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2062) h  -- d = 2062: 3^2 | 269+1
    rw [show (5:ℕ) ^ 2062 = (5 ^ 200) ^ 10 * 5 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 62 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12373 : 12373 ∈ P := S7 12373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12373 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 12373 g12373 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2066) h  -- d = 2066: 13 | 5^2066+1, 4133+1
    rw [show (5:ℕ) ^ 2066 = (5 ^ 200) ^ 10 * 5 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 66 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4133 : 4133 ∈ P := S7 4133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4133 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 4133 g4133 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2078) h  -- d = 2078: 3^2 | 4157+1
    rw [show (5:ℕ) ^ 2078 = (5 ^ 200) ^ 10 * 5 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 78 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4157 : 4157 ∈ P := S7 4157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4157 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4157 g4157 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2122) h  -- d = 2122: 3^2 | 71+1
    rw [show (5:ℕ) ^ 2122 = (5 ^ 200) ^ 10 * 5 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 122 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g38197 : 38197 ∈ P := S7 38197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38197 (by norm_num))
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 38197 g38197 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2126) h  -- d = 2126: 3^2 | 71+1
    rw [show (5:ℕ) ^ 2126 = (5 ^ 200) ^ 10 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4253 : 4253 ∈ P := S7 4253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4253 (by norm_num))
    have g709 : 709 ∈ P := S1 709 (by norm_num) (by norm_num) (hnz (by norm_num)) 4253 g4253 (by norm_num)
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 709 g709 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2174) h  -- d = 2174: 3^2 | 19403+1
    rw [show (5:ℕ) ^ 2174 = (5 ^ 200) ^ 10 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1552237 : 1552237 ∈ P := S7 1552237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1552237 (by norm_num))
    have g776119 : 776119 ∈ P := S1 776119 (by norm_num) (by norm_num) (hnz (by norm_num)) 1552237 g1552237 (by norm_num)
    have g19403 : 19403 ∈ P := S1 19403 (by norm_num) (by norm_num) (hnz (by norm_num)) 776119 g776119 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19403 g19403 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2182) h  -- d = 2182: 3 | 64513013+1, 354265157+1
    rw [show (5:ℕ) ^ 2182 = (5 ^ 200) ^ 10 * 5 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 182 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g64513013 : 64513013 ∈ P := S7 64513013 lp_64513013 (by norm_num) (hnz (by norm_num)) (R 64513013 (by norm_num))
    have g354265157 : 354265157 ∈ P := S7 354265157 lp_354265157 (by norm_num) (hnz (by norm_num)) (R 354265157 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 64513013 g64513013 354265157 g354265157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2186) h  -- d = 2186: 3^2 | 4373+1
    rw [show (5:ℕ) ^ 2186 = (5 ^ 200) ^ 10 * 5 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 186 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4373 : 4373 ∈ P := S7 4373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4373 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4373 g4373 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2194) h  -- d = 2194: 13 | 5^2194+1, 51379093+1
    rw [show (5:ℕ) ^ 2194 = (5 ^ 200) ^ 10 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g51379093 : 51379093 ∈ P := S7 51379093 lp_51379093 (by norm_num) (hnz (by norm_num)) (R 51379093 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 51379093 g51379093 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2206) h  -- d = 2206: 3^2 | 251+1
    rw [show (5:ℕ) ^ 2206 = (5 ^ 200) ^ 11 * 5 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 6 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4826729 : 4826729 ∈ P := S7 4826729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4826729 (by norm_num))
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 4826729 g4826729 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2246) h  -- d = 2246: 7 | 13+1, 4493+1
    rw [show (5:ℕ) ^ 2246 = (5 ^ 200) ^ 11 * 5 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 46 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g4493 : 4493 ∈ P := S7 4493 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4493 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 4493 g4493 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2258) h  -- d = 2258: 3^2 | 4517+1
    rw [show (5:ℕ) ^ 2258 = (5 ^ 200) ^ 11 * 5 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 58 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4517 : 4517 ∈ P := S7 4517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4517 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4517 g4517 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2302) h  -- d = 2302: 3 | 57052769+1, 1901759+1
    rw [show (5:ℕ) ^ 2302 = (5 ^ 200) ^ 11 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g57052769 : 57052769 ∈ P := S7 57052769 lp_57052769 (by norm_num) (hnz (by norm_num)) (R 57052769 (by norm_num))
    have g1901759 : 1901759 ∈ P := S1 1901759 (by norm_num) (by norm_num) (hnz (by norm_num)) 57052769 g57052769 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 57052769 g57052769 1901759 g1901759 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2306) h  -- d = 2306: 3^2 | 142973+1
    rw [show (5:ℕ) ^ 2306 = (5 ^ 200) ^ 11 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g142973 : 142973 ∈ P := S7 142973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 142973 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 142973 g142973 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2326) h  -- d = 2326: 7 | 13+1, 74455261+1
    rw [show (5:ℕ) ^ 2326 = (5 ^ 200) ^ 11 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g148910521 : 148910521 ∈ P := S7 148910521 lp_148910521 (by norm_num) (hnz (by norm_num)) (R 148910521 (by norm_num))
    have g74455261 : 74455261 ∈ P := S1 74455261 lp_74455261 (by norm_num) (hnz (by norm_num)) 148910521 g148910521 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 74455261 g74455261 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2362) h  -- d = 2362: 3^2 | 17+1
    rw [show (5:ℕ) ^ 2362 = (5 ^ 200) ^ 11 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g14173 : 14173 ∈ P := S7 14173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14173 (by norm_num))
    have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 14173 g14173 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 373 g373 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2434) h  -- d = 2434: 3^2 | 17+1
    rw [show (5:ℕ) ^ 2434 = (5 ^ 200) ^ 12 * 5 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 34 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3694813 : 3694813 ∈ P := S7 3694813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3694813 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3694813 g3694813 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

theorem w5_v1_4 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2458) h  -- d = 2458: 7 | 13+1, 98321+1
    rw [show (5:ℕ) ^ 2458 = (5 ^ 200) ^ 12 * 5 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 58 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g98321 : 98321 ∈ P := S7 98321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98321 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 98321 g98321 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2474) h  -- d = 2474: 3^2 | 49481+1
    rw [show (5:ℕ) ^ 2474 = (5 ^ 200) ^ 12 * 5 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 74 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g49481 : 49481 ∈ P := S7 49481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49481 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 49481 g49481 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2554) h  -- d = 2554: 3^2 | 6193961+1
    rw [show (5:ℕ) ^ 2554 = (5 ^ 200) ^ 12 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g61939609 : 61939609 ∈ P := S7 61939609 lp_61939609 (by norm_num) (hnz (by norm_num)) (R 61939609 (by norm_num))
    have g6193961 : 6193961 ∈ P := S1 6193961 (by norm_num) (by norm_num) (hnz (by norm_num)) 61939609 g61939609 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6193961 g6193961 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2566) h  -- d = 2566: 13 | 5^2566+1, 103+1
    rw [show (5:ℕ) ^ 2566 = (5 ^ 200) ^ 12 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g118037 : 118037 ∈ P := S7 118037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 118037 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 118037 g118037 (by norm_num)
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 103 g103 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2578) h  -- d = 2578: 3^2 | 706373+1
    rw [show (5:ℕ) ^ 2578 = (5 ^ 200) ^ 12 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g706373 : 706373 ∈ P := S7 706373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 706373 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 706373 g706373 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2606) h  -- d = 2606: 7 | 13+1, 139+1
    rw [show (5:ℕ) ^ 2606 = (5 ^ 200) ^ 13 * 5 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 6 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g20849 : 20849 ∈ P := S7 20849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20849 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 20849 g20849 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2614) h  -- d = 2614: 3 | 34766201+1, 23+1
    rw [show (5:ℕ) ^ 2614 = (5 ^ 200) ^ 13 * 5 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 14 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g34766201 : 34766201 ∈ P := S7 34766201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34766201 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 34766201 g34766201 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34766201 g34766201 23 g23 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2638) h  -- d = 2638: 3^2 | 42209+1
    rw [show (5:ℕ) ^ 2638 = (5 ^ 200) ^ 13 * 5 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 38 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g42209 : 42209 ∈ P := S7 42209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42209 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 42209 g42209 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2642) h  -- d = 2642: 3^2 | 17+1
    rw [show (5:ℕ) ^ 2642 = (5 ^ 200) ^ 13 * 5 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 42 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g63409 : 63409 ∈ P := S7 63409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63409 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 63409 g63409 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2746) h  -- d = 2746: 7 | 13+1, 16477+1
    rw [show (5:ℕ) ^ 2746 = (5 ^ 200) ^ 13 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g16477 : 16477 ∈ P := S7 16477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16477 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 16477 g16477 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2762) h  -- d = 2762: 3^2 | 7512641+1
    rw [show (5:ℕ) ^ 2762 = (5 ^ 200) ^ 13 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7512641 : 7512641 ∈ P := S7 7512641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7512641 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7512641 g7512641 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2846) h  -- d = 2846: 13 | 5^2846+1, 5693+1
    rw [show (5:ℕ) ^ 2846 = (5 ^ 200) ^ 14 * 5 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 46 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5693 : 5693 ∈ P := S7 5693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5693 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 5693 g5693 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2858) h  -- d = 2858: 3^2 | 40013+1
    rw [show (5:ℕ) ^ 2858 = (5 ^ 200) ^ 14 * 5 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 58 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g40013 : 40013 ∈ P := S7 40013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40013 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 40013 g40013 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2866) h  -- d = 2866: 3^2 | 114641+1
    rw [show (5:ℕ) ^ 2866 = (5 ^ 200) ^ 14 * 5 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 66 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g114641 : 114641 ∈ P := S7 114641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114641 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 114641 g114641 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2894) h  -- d = 2894: 3^2 | 418912289+1
    rw [show (5:ℕ) ^ 2894 = (5 ^ 200) ^ 14 * 5 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 94 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g418912289 : 418912289 ∈ P := S7 418912289 lp_418912289 (by norm_num) (hnz (by norm_num)) (R 418912289 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 418912289 g418912289 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2902) h  -- d = 2902: 3 | 11+1, 10289+1
    rw [show (5:ℕ) ^ 2902 = (5 ^ 200) ^ 14 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g226357 : 226357 ∈ P := S7 226357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 226357 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 226357 g226357 (by norm_num)
    have g10289 : 10289 ∈ P := S1 10289 (by norm_num) (by norm_num) (hnz (by norm_num)) 226357 g226357 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 10289 g10289 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2906) h  -- d = 2906: 3^2 | 5813+1
    rw [show (5:ℕ) ^ 2906 = (5 ^ 200) ^ 14 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5813 : 5813 ∈ P := S7 5813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5813 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5813 g5813 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2918) h  -- d = 2918: 13 | 5^2918+1, 103+1
    rw [show (5:ℕ) ^ 2918 = (5 ^ 200) ^ 14 * 5 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 118 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3624157 : 3624157 ∈ P := S7 3624157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3624157 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 3624157 g3624157 (by norm_num)
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 103 g103 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2942) h  -- d = 2942: 7 | 13+1, 232503319+1
    rw [show (5:ℕ) ^ 2942 = (5 ^ 200) ^ 14 * 5 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 142 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g465006637 : 465006637 ∈ P := S7 465006637 lp_465006637 (by norm_num) (hnz (by norm_num)) (R 465006637 (by norm_num))
    have g232503319 : 232503319 ∈ P := S1 232503319 lp_232503319 (by norm_num) (hnz (by norm_num)) 465006637 g465006637 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 232503319 g232503319 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2962) h  -- d = 2962: 7 | 13+1, 46935853+1
    rw [show (5:ℕ) ^ 2962 = (5 ^ 200) ^ 14 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g46935853 : 46935853 ∈ P := S7 46935853 lp_46935853 (by norm_num) (hnz (by norm_num)) (R 46935853 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 46935853 g46935853 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2974) h  -- d = 2974: 3^2 | 413981+1
    rw [show (5:ℕ) ^ 2974 = (5 ^ 200) ^ 14 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4139809 : 4139809 ∈ P := S7 4139809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4139809 (by norm_num))
    have g413981 : 413981 ∈ P := S1 413981 (by norm_num) (by norm_num) (hnz (by norm_num)) 4139809 g4139809 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 413981 g413981 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2978) h  -- d = 2978: 3^2 | 59561+1
    rw [show (5:ℕ) ^ 2978 = (5 ^ 200) ^ 14 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g59561 : 59561 ∈ P := S7 59561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59561 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59561 g59561 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2998) h  -- d = 2998: 7 | 13+1, 223+1
    rw [show (5:ℕ) ^ 2998 = (5 ^ 200) ^ 14 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g143286413 : 143286413 ∈ P := S7 143286413 lp_143286413 (by norm_num) (hnz (by norm_num)) (R 143286413 (by norm_num))
    have g23881069 : 23881069 ∈ P := S1 23881069 (by norm_num) (by norm_num) (hnz (by norm_num)) 143286413 g143286413 (by norm_num)
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 23881069 g23881069 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 223 g223 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3022) h  -- d = 3022: 13 | 5^3022+1, 816139453+1
    rw [show (5:ℕ) ^ 3022 = (5 ^ 200) ^ 15 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g816139453 : 816139453 ∈ P := S7 816139453 lp_816139453 (by norm_num) (hnz (by norm_num)) (R 816139453 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 816139453 g816139453 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3062) h  -- d = 3062: 3 | 2265881+1, 31367129+1
    rw [show (5:ℕ) ^ 3062 = (5 ^ 200) ^ 15 * 5 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 62 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2265881 : 2265881 ∈ P := S7 2265881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2265881 (by norm_num))
    have g31367129 : 31367129 ∈ P := S7 31367129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31367129 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2265881 g2265881 31367129 g31367129 (by norm_num) (by norm_num)) (by norm_num)

theorem w5_v1_5 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3086) h  -- d = 3086: 3^2 | 6173+1
    rw [show (5:ℕ) ^ 3086 = (5 ^ 200) ^ 15 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6173 : 6173 ∈ P := S7 6173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6173 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6173 g6173 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3098) h  -- d = 3098: 3 | 6197+1, 17293037+1
    rw [show (5:ℕ) ^ 3098 = (5 ^ 200) ^ 15 * 5 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 98 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6197 : 6197 ∈ P := S7 6197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6197 (by norm_num))
    have g17293037 : 17293037 ∈ P := S7 17293037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17293037 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6197 g6197 17293037 g17293037 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3106) h  -- d = 3106: 3 | 1018769+1, 29+1
    rw [show (5:ℕ) ^ 3106 = (5 ^ 200) ^ 15 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1018769 : 1018769 ∈ P := S7 1018769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1018769 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1018769 g1018769 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1018769 g1018769 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3118) h  -- d = 3118: 3 | 106013+1, 17669+1
    rw [show (5:ℕ) ^ 3118 = (5 ^ 200) ^ 15 * 5 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 118 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g106013 : 106013 ∈ P := S7 106013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 106013 (by norm_num))
    have g17669 : 17669 ∈ P := S1 17669 (by norm_num) (by norm_num) (hnz (by norm_num)) 106013 g106013 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 106013 g106013 17669 g17669 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3142) h  -- d = 3142: 3^2 | 1464173+1
    rw [show (5:ℕ) ^ 3142 = (5 ^ 200) ^ 15 * 5 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 142 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1464173 : 1464173 ∈ P := S7 1464173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1464173 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1464173 g1464173 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3158) h  -- d = 3158: 3^2 | 6317+1
    rw [show (5:ℕ) ^ 3158 = (5 ^ 200) ^ 15 * 5 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 158 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6317 : 6317 ∈ P := S7 6317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6317 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6317 g6317 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3194) h  -- d = 3194: 11^2 | 170851+1
    rw [show (5:ℕ) ^ 3194 = (5 ^ 200) ^ 15 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g19477013 : 19477013 ∈ P := S7 19477013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19477013 (by norm_num))
    have g170851 : 170851 ∈ P := S1 170851 (by norm_num) (by norm_num) (hnz (by norm_num)) 19477013 g19477013 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 170851 g170851 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3202) h  -- d = 3202: 7 | 13+1, 57637+1
    rw [show (5:ℕ) ^ 3202 = (5 ^ 200) ^ 16 * 5 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 2 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g57637 : 57637 ∈ P := S7 57637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57637 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 57637 g57637 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3214) h  -- d = 3214: 3 | 1131329+1, 430335317+1
    rw [show (5:ℕ) ^ 3214 = (5 ^ 200) ^ 16 * 5 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 14 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1131329 : 1131329 ∈ P := S7 1131329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1131329 (by norm_num))
    have g430335317 : 430335317 ∈ P := S7 430335317 lp_430335317 (by norm_num) (hnz (by norm_num)) (R 430335317 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1131329 g1131329 430335317 g430335317 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3254) h  -- d = 3254: 3^2 | 45557+1
    rw [show (5:ℕ) ^ 3254 = (5 ^ 200) ^ 16 * 5 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 54 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g45557 : 45557 ∈ P := S7 45557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45557 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45557 g45557 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3274) h  -- d = 3274: 3^2 | 386333+1
    rw [show (5:ℕ) ^ 3274 = (5 ^ 200) ^ 16 * 5 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 74 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g386333 : 386333 ∈ P := S7 386333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 386333 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 386333 g386333 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3326) h  -- d = 3326: 3^2 | 226169+1
    rw [show (5:ℕ) ^ 3326 = (5 ^ 200) ^ 16 * 5 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 126 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g226169 : 226169 ∈ P := S7 226169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 226169 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 226169 g226169 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3338) h  -- d = 3338: 3^2 | 847853+1
    rw [show (5:ℕ) ^ 3338 = (5 ^ 200) ^ 16 * 5 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 138 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g847853 : 847853 ∈ P := S7 847853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 847853 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 847853 g847853 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3386) h  -- d = 3386: 13 | 5^3386+1, 125288773+1
    rw [show (5:ℕ) ^ 3386 = (5 ^ 200) ^ 16 * 5 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 186 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g125288773 : 125288773 ∈ P := S7 125288773 lp_125288773 (by norm_num) (hnz (by norm_num)) (R 125288773 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 125288773 g125288773 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3394) h  -- d = 3394: 7 | 13+1, 196853+1
    rw [show (5:ℕ) ^ 3394 = (5 ^ 200) ^ 16 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g196853 : 196853 ∈ P := S7 196853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 196853 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 196853 g196853 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3482) h  -- d = 3482: 7 | 13+1, 2659+1
    rw [show (5:ℕ) ^ 3482 = (5 ^ 200) ^ 17 * 5 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 82 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g292489 : 292489 ∈ P := S7 292489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 292489 (by norm_num))
    have g2659 : 2659 ∈ P := S1 2659 (by norm_num) (by norm_num) (hnz (by norm_num)) 292489 g292489 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2659 g2659 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3494) h  -- d = 3494: 3^2 | 322613+1
    rw [show (5:ℕ) ^ 3494 = (5 ^ 200) ^ 17 * 5 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 94 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1935677 : 1935677 ∈ P := S7 1935677 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1935677 (by norm_num))
    have g322613 : 322613 ∈ P := S1 322613 (by norm_num) (by norm_num) (hnz (by norm_num)) 1935677 g1935677 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 322613 g322613 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3506) h  -- d = 3506: 7 | 13+1, 7013+1
    rw [show (5:ℕ) ^ 3506 = (5 ^ 200) ^ 17 * 5 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 106 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g7013 : 7013 ∈ P := S7 7013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7013 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 7013 g7013 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3518) h  -- d = 3518: 3 | 49253+1, 821+1
    rw [show (5:ℕ) ^ 3518 = (5 ^ 200) ^ 17 * 5 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 118 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g49253 : 49253 ∈ P := S7 49253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49253 (by norm_num))
    have g8209 : 8209 ∈ P := S1 8209 (by norm_num) (by norm_num) (hnz (by norm_num)) 49253 g49253 (by norm_num)
    have g821 : 821 ∈ P := S1 821 (by norm_num) (by norm_num) (hnz (by norm_num)) 8209 g8209 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 49253 g49253 821 g821 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3566) h  -- d = 3566: 3^2 | 7731089+1
    rw [show (5:ℕ) ^ 3566 = (5 ^ 200) ^ 17 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7731089 : 7731089 ∈ P := S7 7731089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7731089 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7731089 g7731089 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3574) h  -- d = 3574: 3^2 | 185849+1
    rw [show (5:ℕ) ^ 3574 = (5 ^ 200) ^ 17 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g185849 : 185849 ∈ P := S7 185849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 185849 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 185849 g185849 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3734) h  -- d = 3734: 7 | 13+1, 67213+1
    rw [show (5:ℕ) ^ 3734 = (5 ^ 200) ^ 18 * 5 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 134 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g67213 : 67213 ∈ P := S7 67213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67213 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 67213 g67213 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3742) h  -- d = 3742: 3 | 14969+1, 563717333+1
    rw [show (5:ℕ) ^ 3742 = (5 ^ 200) ^ 18 * 5 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 142 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g14969 : 14969 ∈ P := S7 14969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14969 (by norm_num))
    have g563717333 : 563717333 ∈ P := S7 563717333 lp_563717333 (by norm_num) (hnz (by norm_num)) (R 563717333 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14969 g14969 563717333 g563717333 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3746) h  -- d = 3746: 3^2 | 97397+1
    rw [show (5:ℕ) ^ 3746 = (5 ^ 200) ^ 18 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g97397 : 97397 ∈ P := S7 97397 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97397 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 97397 g97397 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3754) h  -- d = 3754: 3 | 9880529+1, 11+1
    rw [show (5:ℕ) ^ 3754 = (5 ^ 200) ^ 18 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9880529 : 9880529 ∈ P := S7 9880529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9880529 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9880529 g9880529 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9880529 g9880529 11 g11 (by norm_num) (by norm_num)) (by norm_num)

theorem w5_v1_6 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3758) h  -- d = 3758: 7 | 13+1, 7517+1
    rw [show (5:ℕ) ^ 3758 = (5 ^ 200) ^ 18 * 5 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 158 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g7517 : 7517 ∈ P := S7 7517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7517 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 7517 g7517 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3778) h  -- d = 3778: 13 | 5^3778+1, 60449+1
    rw [show (5:ℕ) ^ 3778 = (5 ^ 200) ^ 18 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g60449 : 60449 ∈ P := S7 60449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 60449 (by norm_num))
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 60449 g60449 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3814) h  -- d = 3814: 3^2 | 17+1
    rw [show (5:ℕ) ^ 3814 = (5 ^ 200) ^ 19 * 5 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 14 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g21808453 : 21808453 ∈ P := S7 21808453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21808453 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 21808453 g21808453 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 271 g271 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3866) h  -- d = 3866: 3 | 100517+1, 11+1
    rw [show (5:ℕ) ^ 3866 = (5 ^ 200) ^ 19 * 5 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 66 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g100517 : 100517 ∈ P := S7 100517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 100517 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 100517 g100517 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 100517 g100517 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3898) h  -- d = 3898: 3 | 296249+1, 77780693+1
    rw [show (5:ℕ) ^ 3898 = (5 ^ 200) ^ 19 * 5 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 98 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g296249 : 296249 ∈ P := S7 296249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 296249 (by norm_num))
    have g77780693 : 77780693 ∈ P := S7 77780693 lp_77780693 (by norm_num) (hnz (by norm_num)) (R 77780693 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 296249 g296249 77780693 g77780693 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3974) h  -- d = 3974: 3^2 | 3703769+1
    rw [show (5:ℕ) ^ 3974 = (5 ^ 200) ^ 19 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3703769 : 3703769 ∈ P := S7 3703769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3703769 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3703769 g3703769 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3998) h  -- d = 3998: 3^2 | 17+1
    rw [show (5:ℕ) ^ 3998 = (5 ^ 200) ^ 19 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g66694637 : 66694637 ∈ P := S7 66694637 lp_66694637 (by norm_num) (hnz (by norm_num)) (R 66694637 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 66694637 g66694637 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4006) h  -- d = 4006: 7 | 13+1, 687838213+1
    rw [show (5:ℕ) ^ 4006 = (5 ^ 200) ^ 20 * 5 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 6 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g687838213 : 687838213 ∈ P := S7 687838213 lp_687838213 (by norm_num) (hnz (by norm_num)) (R 687838213 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 687838213 g687838213 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4022) h  -- d = 4022: 3 | 418289+1, 63161489+1
    rw [show (5:ℕ) ^ 4022 = (5 ^ 200) ^ 20 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g418289 : 418289 ∈ P := S7 418289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 418289 (by norm_num))
    have g63161489 : 63161489 ∈ P := S7 63161489 lp_63161489 (by norm_num) (hnz (by norm_num)) (R 63161489 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 418289 g418289 63161489 g63161489 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4034) h  -- d = 4034: 3^2 | 9413+1
    rw [show (5:ℕ) ^ 4034 = (5 ^ 200) ^ 20 * 5 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 34 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g56477 : 56477 ∈ P := S7 56477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56477 (by norm_num))
    have g9413 : 9413 ∈ P := S1 9413 (by norm_num) (by norm_num) (hnz (by norm_num)) 56477 g56477 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9413 g9413 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4054) h  -- d = 4054: 3 | 227+1, 23+1
    rw [show (5:ℕ) ^ 4054 = (5 ^ 200) ^ 20 * 5 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 54 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12891721 : 12891721 ∈ P := S7 12891721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12891721 (by norm_num))
    have g207931 : 207931 ∈ P := S1 207931 (by norm_num) (by norm_num) (hnz (by norm_num)) 12891721 g12891721 (by norm_num)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 207931 g207931 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 207931 g207931 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 229 g229 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 23 g23 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4058) h  -- d = 4058: 3^2 | 8117+1
    rw [show (5:ℕ) ^ 4058 = (5 ^ 200) ^ 20 * 5 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 58 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8117 : 8117 ∈ P := S7 8117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8117 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8117 g8117 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4162) h  -- d = 4162: 3^2 | 16649+1
    rw [show (5:ℕ) ^ 4162 = (5 ^ 200) ^ 20 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g16649 : 16649 ∈ P := S7 16649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16649 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16649 g16649 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4166) h  -- d = 4166: 3 | 5082521+1, 101+1
    rw [show (5:ℕ) ^ 4166 = (5 ^ 200) ^ 20 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5082521 : 5082521 ∈ P := S7 5082521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5082521 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 5082521 g5082521 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5082521 g5082521 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4174) h  -- d = 4174: 7 | 13+1, 1076893+1
    rw [show (5:ℕ) ^ 4174 = (5 ^ 200) ^ 20 * 5 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 174 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g1076893 : 1076893 ∈ P := S7 1076893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1076893 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1076893 g1076893 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4178) h  -- d = 4178: 7 | 13+1, 36097921+1
    rw [show (5:ℕ) ^ 4178 = (5 ^ 200) ^ 20 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g36097921 : 36097921 ∈ P := S7 36097921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36097921 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 36097921 g36097921 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4198) h  -- d = 4198: 3 | 596117+1, 1361+1
    rw [show (5:ℕ) ^ 4198 = (5 ^ 200) ^ 20 * 5 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 198 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g596117 : 596117 ∈ P := S7 596117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 596117 (by norm_num))
    have g1361 : 1361 ∈ P := S1 1361 (by norm_num) (by norm_num) (hnz (by norm_num)) 596117 g596117 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 596117 g596117 1361 g1361 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4222) h  -- d = 4222: 3^2 | 17+1
    rw [show (5:ℕ) ^ 4222 = (5 ^ 200) ^ 21 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g35718121 : 35718121 ∈ P := S7 35718121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35718121 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 35718121 g35718121 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4274) h  -- d = 4274: 3^2 | 162413+1
    rw [show (5:ℕ) ^ 4274 = (5 ^ 200) ^ 21 * 5 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 74 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g162413 : 162413 ∈ P := S7 162413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 162413 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 162413 g162413 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4282) h  -- d = 4282: 3 | 248357+1, 29+1
    rw [show (5:ℕ) ^ 4282 = (5 ^ 200) ^ 21 * 5 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 82 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g248357 : 248357 ∈ P := S7 248357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 248357 (by norm_num))
    have g25693 : 25693 ∈ P := S7 25693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25693 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25693 g25693 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 248357 g248357 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4286) h  -- d = 4286: 3 | 8573+1, 368597+1
    rw [show (5:ℕ) ^ 4286 = (5 ^ 200) ^ 21 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8573 : 8573 ∈ P := S7 8573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8573 (by norm_num))
    have g368597 : 368597 ∈ P := S7 368597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 368597 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8573 g8573 368597 g368597 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4322) h  -- d = 4322: 3^2 | 46089809+1
    rw [show (5:ℕ) ^ 4322 = (5 ^ 200) ^ 21 * 5 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 122 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g46089809 : 46089809 ∈ P := S7 46089809 lp_46089809 (by norm_num) (hnz (by norm_num)) (R 46089809 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 46089809 g46089809 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4406) h  -- d = 4406: 13 | 5^4406+1, 323801347+1
    rw [show (5:ℕ) ^ 4406 = (5 ^ 200) ^ 22 * 5 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 6 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g647602693 : 647602693 ∈ P := S7 647602693 lp_647602693 (by norm_num) (hnz (by norm_num)) (R 647602693 (by norm_num))
    have g323801347 : 323801347 ∈ P := S1 323801347 lp_323801347 (by norm_num) (hnz (by norm_num)) 647602693 g647602693 (by norm_num)
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 323801347 g323801347 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4426) h  -- d = 4426: 3 | 97373+1, 16229+1
    rw [show (5:ℕ) ^ 4426 = (5 ^ 200) ^ 22 * 5 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 26 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g97373 : 97373 ∈ P := S7 97373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97373 (by norm_num))
    have g16229 : 16229 ∈ P := S1 16229 (by norm_num) (by norm_num) (hnz (by norm_num)) 97373 g97373 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 97373 g97373 16229 g16229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4474) h  -- d = 4474: 3^2 | 16703+1
    rw [show (5:ℕ) ^ 4474 = (5 ^ 200) ^ 22 * 5 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 74 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g501089 : 501089 ∈ P := S7 501089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 501089 (by norm_num))
    have g16703 : 16703 ∈ P := S1 16703 (by norm_num) (by norm_num) (hnz (by norm_num)) 501089 g501089 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16703 g16703 (by norm_num)

theorem w5_v1_7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4478) h  -- d = 4478: 3^2 | 3206249+1
    rw [show (5:ℕ) ^ 4478 = (5 ^ 200) ^ 22 * 5 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 78 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3206249 : 3206249 ∈ P := S7 3206249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3206249 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3206249 g3206249 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4502) h  -- d = 4502: 3 | 495760241+1, 587+1
    rw [show (5:ℕ) ^ 4502 = (5 ^ 200) ^ 22 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g495760241 : 495760241 ∈ P := S7 495760241 lp_495760241 (by norm_num) (hnz (by norm_num)) (R 495760241 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 495760241 g495760241 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 495760241 g495760241 587 g587 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4534) h  -- d = 4534: 7^2 | 24728437+1
    rw [show (5:ℕ) ^ 4534 = (5 ^ 200) ^ 22 * 5 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 134 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24728437 : 24728437 ∈ P := S7 24728437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24728437 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 24728437 g24728437 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4546) h  -- d = 4546: 3^2 | 593+1
    rw [show (5:ℕ) ^ 4546 = (5 ^ 200) ^ 22 * 5 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 146 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g27277 : 27277 ∈ P := S7 27277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27277 (by norm_num))
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 27277 g27277 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 593 g593 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4562) h  -- d = 4562: 13 | 5^4562+1, 1039+1
    rw [show (5:ℕ) ^ 4562 = (5 ^ 200) ^ 22 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g377021929 : 377021929 ∈ P := S7 377021929 lp_377021929 (by norm_num) (hnz (by norm_num)) (R 377021929 (by norm_num))
    have g1039 : 1039 ∈ P := S1 1039 (by norm_num) (by norm_num) (hnz (by norm_num)) 377021929 g377021929 (by norm_num)
    exact S8 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 1039 g1039 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4586) h  -- d = 4586: 3 | 9173+1, 40567757+1
    rw [show (5:ℕ) ^ 4586 = (5 ^ 200) ^ 22 * 5 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 186 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9173 : 9173 ∈ P := S7 9173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9173 (by norm_num))
    have g40567757 : 40567757 ∈ P := S7 40567757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40567757 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9173 g9173 40567757 g40567757 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4594) h  -- d = 4594: 3^2 | 17+1
    rw [show (5:ℕ) ^ 4594 = (5 ^ 200) ^ 22 * 5 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 194 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8627533 : 8627533 ∈ P := S7 8627533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8627533 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 8627533 g8627533 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4618) h  -- d = 4618: 3^2 | 53+1
    rw [show (5:ℕ) ^ 4618 = (5 ^ 200) ^ 23 * 5 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 18 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g628049 : 628049 ∈ P := S7 628049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 628049 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 628049 g628049 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4678) h  -- d = 4678: 3^2 | 720413+1
    rw [show (5:ℕ) ^ 4678 = (5 ^ 200) ^ 23 * 5 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 78 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g720413 : 720413 ∈ P := S7 720413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 720413 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 720413 g720413 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4682) h  -- d = 4682: 3^2 | 19758041+1
    rw [show (5:ℕ) ^ 4682 = (5 ^ 200) ^ 23 * 5 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 82 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g19758041 : 19758041 ∈ P := S7 19758041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19758041 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19758041 g19758041 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4702) h  -- d = 4702: 3 | 98930081+1, 445631+1
    rw [show (5:ℕ) ^ 4702 = (5 ^ 200) ^ 23 * 5 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 102 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g98930081 : 98930081 ∈ P := S7 98930081 lp_98930081 (by norm_num) (hnz (by norm_num)) (R 98930081 (by norm_num))
    have g445631 : 445631 ∈ P := S1 445631 (by norm_num) (by norm_num) (hnz (by norm_num)) 98930081 g98930081 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 98930081 g98930081 445631 g445631 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4714) h  -- d = 4714: 3^2 | 17+1
    rw [show (5:ℕ) ^ 4714 = (5 ^ 200) ^ 23 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g254557 : 254557 ∈ P := S7 254557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 254557 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 254557 g254557 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4754) h  -- d = 4754: 3^2 | 910352969+1
    rw [show (5:ℕ) ^ 4754 = (5 ^ 200) ^ 23 * 5 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 154 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g910352969 : 910352969 ∈ P := S7 910352969 lp_910352969 (by norm_num) (hnz (by norm_num)) (R 910352969 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 910352969 g910352969 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4762) h  -- d = 4762: 7 | 13+1, 95230477+1
    rw [show (5:ℕ) ^ 4762 = (5 ^ 200) ^ 23 * 5 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 162 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g95230477 : 95230477 ∈ P := S7 95230477 lp_95230477 (by norm_num) (hnz (by norm_num)) (R 95230477 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 95230477 g95230477 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4766) h  -- d = 4766: 7 | 13+1, 9533+1
    rw [show (5:ℕ) ^ 4766 = (5 ^ 200) ^ 23 * 5 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 166 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g9533 : 9533 ∈ P := S7 9533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9533 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 9533 g9533 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4778) h  -- d = 4778: 3^2 | 17+1
    rw [show (5:ℕ) ^ 4778 = (5 ^ 200) ^ 23 * 5 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 178 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g273559613 : 273559613 ∈ P := S7 273559613 lp_273559613 (by norm_num) (hnz (by norm_num)) (R 273559613 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 273559613 g273559613 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4822) h  -- d = 4822: 3^2 | 17+1
    rw [show (5:ℕ) ^ 4822 = (5 ^ 200) ^ 24 * 5 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 22 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g28933 : 28933 ∈ P := S7 28933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28933 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 28933 g28933 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4874) h  -- d = 4874: 3 | 740849+1, 26417081+1
    rw [show (5:ℕ) ^ 4874 = (5 ^ 200) ^ 24 * 5 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 74 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g740849 : 740849 ∈ P := S7 740849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 740849 (by norm_num))
    have g26417081 : 26417081 ∈ P := S7 26417081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26417081 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 740849 g740849 26417081 g26417081 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4882) h  -- d = 4882: 3^2 | 17+1
    rw [show (5:ℕ) ^ 4882 = (5 ^ 200) ^ 24 * 5 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 82 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g605369 : 605369 ∈ P := S7 605369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 605369 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 605369 g605369 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4894) h  -- d = 4894: 3^2 | 505061+1
    rw [show (5:ℕ) ^ 4894 = (5 ^ 200) ^ 24 * 5 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 94 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5050609 : 5050609 ∈ P := S7 5050609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5050609 (by norm_num))
    have g505061 : 505061 ∈ P := S1 505061 (by norm_num) (by norm_num) (hnz (by norm_num)) 5050609 g5050609 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 505061 g505061 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4934) h  -- d = 4934: 3 | 4894529+1, 191+1
    rw [show (5:ℕ) ^ 4934 = (5 ^ 200) ^ 24 * 5 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 134 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4894529 : 4894529 ∈ P := S7 4894529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4894529 (by norm_num))
    have g59209 : 59209 ∈ P := S7 59209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59209 (by norm_num))
    have g191 : 191 ∈ P := S1 191 (by norm_num) (by norm_num) (hnz (by norm_num)) 59209 g59209 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4894529 g4894529 191 g191 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5042) h  -- d = 5042: 7 | 13+1, 30253+1
    rw [show (5:ℕ) ^ 5042 = (5 ^ 200) ^ 25 * 5 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 42 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g30253 : 30253 ∈ P := S7 30253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30253 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 30253 g30253 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5062) h  -- d = 5062: 3^2 | 20249+1
    rw [show (5:ℕ) ^ 5062 = (5 ^ 200) ^ 25 * 5 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 62 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g20249 : 20249 ∈ P := S7 20249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20249 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20249 g20249 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5086) h  -- d = 5086: 7 | 13+1, 15259+1
    rw [show (5:ℕ) ^ 5086 = (5 ^ 200) ^ 25 * 5 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 86 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g30517 : 30517 ∈ P := S7 30517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30517 (by norm_num))
    have g15259 : 15259 ∈ P := S1 15259 (by norm_num) (by norm_num) (hnz (by norm_num)) 30517 g30517 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 15259 g15259 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5114) h  -- d = 5114: 7 | 13+1, 3344557+1
    rw [show (5:ℕ) ^ 5114 = (5 ^ 200) ^ 25 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S7 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g3344557 : 3344557 ∈ P := S7 3344557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3344557 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3344557 g3344557 (by norm_num) (by norm_num)) (by norm_num)

theorem w5_v1_8 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({5182, 5234, 5266, 5314} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5182) h  -- d = 5182: 17^2 | 1733+1
    rw [show (5:ℕ) ^ 5182 = (5 ^ 200) ^ 25 * 5 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 182 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1057129 : 1057129 ∈ P := S7 1057129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1057129 (by norm_num))
    have g1733 : 1733 ∈ P := S1 1733 (by norm_num) (by norm_num) (hnz (by norm_num)) 1057129 g1057129 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1733 g1733 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5234) h  -- d = 5234: 3 | 104681+1, 239+1
    rw [show (5:ℕ) ^ 5234 = (5 ^ 200) ^ 26 * 5 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 34 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g104681 : 104681 ∈ P := S7 104681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104681 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 104681 g104681 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 104681 g104681 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5266) h  -- d = 5266: 3 | 5897921+1, 113+1
    rw [show (5:ℕ) ^ 5266 = (5 ^ 200) ^ 26 * 5 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 66 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5897921 : 5897921 ∈ P := S7 5897921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5897921 (by norm_num))
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 5897921 g5897921 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5897921 g5897921 113 g113 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5314) h  -- d = 5314: 3^2 | 17+1
    rw [show (5:ℕ) ^ 5314 = (5 ^ 200) ^ 26 * 5 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 114 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g318841 : 318841 ∈ P := S7 318841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 318841 (by norm_num))
    have g159421 : 159421 ∈ P := S1 159421 (by norm_num) (by norm_num) (hnz (by norm_num)) 318841 g318841 (by norm_num)
    have g1009 : 1009 ∈ P := S1 1009 (by norm_num) (by norm_num) (hnz (by norm_num)) 159421 g159421 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 1009 g1009 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

theorem w5_v2_0 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({292, 356, 388, 428, 436, 524, 548, 604, 652, 692, 716, 724, 772, 916, 932, 956, 964, 1004, 1076, 1084, 1124, 1132, 1172, 1244, 1252} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 292) h  -- d = 292: 7 | 38907833+1, 463189+1
    rw [show (5:ℕ) ^ 292 = (5 ^ 200) ^ 1 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g38907833 : 38907833 ∈ P := S7 38907833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38907833 (by norm_num))
    have g926377 : 926377 ∈ P := S1 926377 (by norm_num) (by norm_num) (hnz (by norm_num)) 38907833 g38907833 (by norm_num)
    have g463189 : 463189 ∈ P := S1 463189 (by norm_num) (by norm_num) (hnz (by norm_num)) 926377 g926377 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 38907833 g38907833 463189 g463189 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 356) h  -- d = 356: 3^2 | 107+1
    rw [show (5:ℕ) ^ 356 = (5 ^ 200) ^ 1 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2137 : 2137 ∈ P := S7 2137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2137 (by norm_num))
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 2137 g2137 (by norm_num)
    have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 1069 g1069 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 107 g107 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 388) h  -- d = 388: 3^2 | 55619+1
    rw [show (5:ℕ) ^ 388 = (5 ^ 200) ^ 1 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 1 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2558473 : 2558473 ∈ P := S7 2558473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2558473 (by norm_num))
    have g55619 : 55619 ∈ P := S1 55619 (by norm_num) (by norm_num) (hnz (by norm_num)) 2558473 g2558473 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 55619 g55619 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 428) h  -- d = 428: 3 | 857+1, 11+1
    rw [show (5:ℕ) ^ 428 = (5 ^ 200) ^ 2 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g857 : 857 ∈ P := S7 857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 857 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 857 g857 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 857 g857 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 436) h  -- d = 436: 3^2 | 464777+1
    rw [show (5:ℕ) ^ 436 = (5 ^ 200) ^ 2 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g464777 : 464777 ∈ P := S7 464777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 464777 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 464777 g464777 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 524) h  -- d = 524: 11^2 | 193357+1
    rw [show (5:ℕ) ^ 524 = (5 ^ 200) ^ 2 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g386713 : 386713 ∈ P := S7 386713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 386713 (by norm_num))
    have g193357 : 193357 ∈ P := S1 193357 (by norm_num) (by norm_num) (hnz (by norm_num)) 386713 g386713 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 193357 g193357 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 548) h  -- d = 548: 3^2 | 1097+1
    rw [show (5:ℕ) ^ 548 = (5 ^ 200) ^ 2 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 2 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1097 : 1097 ∈ P := S7 1097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1097 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1097 g1097 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 604) h  -- d = 604: 7^2 | 110455897+1
    rw [show (5:ℕ) ^ 604 = (5 ^ 200) ^ 3 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g110455897 : 110455897 ∈ P := S7 110455897 lp_110455897 (by norm_num) (hnz (by norm_num)) (R 110455897 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 110455897 g110455897 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 652) h  -- d = 652: 3 | 11+1, 2273+1
    rw [show (5:ℕ) ^ 652 = (5 ^ 200) ^ 3 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g51524953 : 51524953 ∈ P := S7 51524953 lp_51524953 (by norm_num) (hnz (by norm_num)) (R 51524953 (by norm_num))
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 51524953 g51524953 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 (by norm_num)
    have g18181 : 18181 ∈ P := S1 18181 (by norm_num) (by norm_num) (hnz (by norm_num)) 51524953 g51524953 (by norm_num)
    have g9091 : 9091 ∈ P := S1 9091 (by norm_num) (by norm_num) (hnz (by norm_num)) 18181 g18181 (by norm_num)
    have g2273 : 2273 ∈ P := S1 2273 (by norm_num) (by norm_num) (hnz (by norm_num)) 9091 g9091 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 2273 g2273 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 692) h  -- d = 692: 3^2 | 13841+1
    rw [show (5:ℕ) ^ 692 = (5 ^ 200) ^ 3 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13841 : 13841 ∈ P := S7 13841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13841 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13841 g13841 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 716) h  -- d = 716: 3 | 1433+1, 239+1
    rw [show (5:ℕ) ^ 716 = (5 ^ 200) ^ 3 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1433 : 1433 ∈ P := S7 1433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1433 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 1433 g1433 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1433 g1433 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 724) h  -- d = 724: 79 | 8689+1, 157+1
    rw [show (5:ℕ) ^ 724 = (5 ^ 200) ^ 3 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8689 : 8689 ∈ P := S7 8689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8689 (by norm_num))
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 8689 g8689 157 g157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 772) h  -- d = 772: 3 | 3089+1, 16956209+1
    rw [show (5:ℕ) ^ 772 = (5 ^ 200) ^ 3 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 3 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3089 : 3089 ∈ P := S7 3089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3089 (by norm_num))
    have g16956209 : 16956209 ∈ P := S7 16956209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16956209 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3089 g3089 16956209 g16956209 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 916) h  -- d = 916: 3 | 5076473+1, 11+1
    rw [show (5:ℕ) ^ 916 = (5 ^ 200) ^ 4 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5076473 : 5076473 ∈ P := S7 5076473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5076473 (by norm_num))
    have g1759 : 1759 ∈ P := S1 1759 (by norm_num) (by norm_num) (hnz (by norm_num)) 5076473 g5076473 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1759 g1759 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5076473 g5076473 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 932) h  -- d = 932: 3 | 101+1, 1559+1
    rw [show (5:ℕ) ^ 932 = (5 ^ 200) ^ 4 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5983441 : 5983441 ∈ P := S7 5983441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5983441 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 5983441 g5983441 (by norm_num)
    have g1559 : 1559 ∈ P := S1 1559 (by norm_num) (by norm_num) (hnz (by norm_num)) 5983441 g5983441 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 1559 g1559 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 956) h  -- d = 956: 3 | 1913+1, 11+1
    rw [show (5:ℕ) ^ 956 = (5 ^ 200) ^ 4 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1913 : 1913 ∈ P := S7 1913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1913 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1913 g1913 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1913 g1913 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 964) h  -- d = 964: 79 | 157+1, 631+1
    rw [show (5:ℕ) ^ 964 = (5 ^ 200) ^ 4 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 4 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    have g17101361 : 17101361 ∈ P := S7 17101361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17101361 (by norm_num))
    have g631 : 631 ∈ P := S1 631 (by norm_num) (by norm_num) (hnz (by norm_num)) 17101361 g17101361 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 631 g631 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1004) h  -- d = 1004: 3^2 | 14057+1
    rw [show (5:ℕ) ^ 1004 = (5 ^ 200) ^ 5 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g14057 : 14057 ∈ P := S7 14057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14057 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14057 g14057 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1076) h  -- d = 1076: 3 | 2153+1, 93375281+1
    rw [show (5:ℕ) ^ 1076 = (5 ^ 200) ^ 5 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2153 : 2153 ∈ P := S7 2153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2153 (by norm_num))
    have g93375281 : 93375281 ∈ P := S7 93375281 lp_93375281 (by norm_num) (hnz (by norm_num)) (R 93375281 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2153 g2153 93375281 g93375281 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1084) h  -- d = 1084: 3^2 | 431+1
    rw [show (5:ℕ) ^ 1084 = (5 ^ 200) ^ 5 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5677993 : 5677993 ∈ P := S7 5677993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5677993 (by norm_num))
    have g431 : 431 ∈ P := S1 431 (by norm_num) (by norm_num) (hnz (by norm_num)) 5677993 g5677993 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 431 g431 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1124) h  -- d = 1124: 79 | 106328153+1, 157+1
    rw [show (5:ℕ) ^ 1124 = (5 ^ 200) ^ 5 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g106328153 : 106328153 ∈ P := S7 106328153 lp_106328153 (by norm_num) (hnz (by norm_num)) (R 106328153 (by norm_num))
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 106328153 g106328153 157 g157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1132) h  -- d = 1132: 3^2 | 520721+1
    rw [show (5:ℕ) ^ 1132 = (5 ^ 200) ^ 5 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g520721 : 520721 ∈ P := S7 520721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 520721 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 520721 g520721 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1172) h  -- d = 1172: 37^2 | 246127033+1
    rw [show (5:ℕ) ^ 1172 = (5 ^ 200) ^ 5 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 5 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g246127033 : 246127033 ∈ P := S7 246127033 lp_246127033 (by norm_num) (hnz (by norm_num)) (R 246127033 (by norm_num))
    exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 246127033 g246127033 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1244) h  -- d = 1244: 3^2 | 6682769+1
    rw [show (5:ℕ) ^ 1244 = (5 ^ 200) ^ 6 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6682769 : 6682769 ∈ P := S7 6682769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6682769 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6682769 g6682769 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1252) h  -- d = 1252: 313^2 | 5^1252+1
    rw [show (5:ℕ) ^ 1252 = (5 ^ 200) ^ 6 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    exact S_sq hP (hK5 e) E (c := 313) (by norm_num) (by norm_num) (hnz (by norm_num)) (((R (313 * 313) (by norm_num)).mul_left _).mul_right _)

theorem w5_v2_1 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({1268, 1324, 1388, 1396, 1436, 1492, 1588, 1604, 1676, 1724, 1732, 1756, 1796, 1844, 1868, 1916, 1964, 2036, 2084, 2092, 2164, 2228, 2284, 2308, 2396} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1268) h  -- d = 1268: 3 | 351050873+1, 4127+1
    rw [show (5:ℕ) ^ 1268 = (5 ^ 200) ^ 6 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g351050873 : 351050873 ∈ P := S7 351050873 lp_351050873 (by norm_num) (hnz (by norm_num)) (R 351050873 (by norm_num))
    have g4127 : 4127 ∈ P := S1 4127 (by norm_num) (by norm_num) (hnz (by norm_num)) 351050873 g351050873 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 351050873 g351050873 4127 g4127 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1324) h  -- d = 1324: 7 | 8727809+1, 13+1
    rw [show (5:ℕ) ^ 1324 = (5 ^ 200) ^ 6 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8727809 : 8727809 ∈ P := S7 8727809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8727809 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 8727809 g8727809 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 8727809 g8727809 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1388) h  -- d = 1388: 3 | 2777+1, 19433+1
    rw [show (5:ℕ) ^ 1388 = (5 ^ 200) ^ 6 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2777 : 2777 ∈ P := S7 2777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2777 (by norm_num))
    have g19433 : 19433 ∈ P := S7 19433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19433 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2777 g2777 19433 g19433 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1396) h  -- d = 1396: 3 | 39089+1, 457889+1
    rw [show (5:ℕ) ^ 1396 = (5 ^ 200) ^ 6 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 6 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g39089 : 39089 ∈ P := S7 39089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39089 (by norm_num))
    have g457889 : 457889 ∈ P := S7 457889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 457889 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 39089 g39089 457889 g457889 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1436) h  -- d = 1436: 3^2 | 17+1
    rw [show (5:ℕ) ^ 1436 = (5 ^ 200) ^ 7 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g347513 : 347513 ∈ P := S7 347513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 347513 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 347513 g347513 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1492) h  -- d = 1492: 3^2 | 53+1
    rw [show (5:ℕ) ^ 1492 = (5 ^ 200) ^ 7 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g98473 : 98473 ∈ P := S7 98473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98473 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 98473 g98473 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1588) h  -- d = 1588: 3^2 | 63521+1
    rw [show (5:ℕ) ^ 1588 = (5 ^ 200) ^ 7 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 7 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g63521 : 63521 ∈ P := S7 63521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63521 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 63521 g63521 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1604) h  -- d = 1604: 3 | 51329+1, 29+1
    rw [show (5:ℕ) ^ 1604 = (5 ^ 200) ^ 8 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g51329 : 51329 ∈ P := S7 51329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51329 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 51329 g51329 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 51329 g51329 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1676) h  -- d = 1676: 3^2 | 17+1
    rw [show (5:ℕ) ^ 1676 = (5 ^ 200) ^ 8 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g301681 : 301681 ∈ P := S7 301681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 301681 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 301681 g301681 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1724) h  -- d = 1724: 3 | 59+1, 263+1
    rw [show (5:ℕ) ^ 1724 = (5 ^ 200) ^ 8 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g31033 : 31033 ∈ P := S7 31033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31033 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 31033 g31033 (by norm_num)
    have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 31033 g31033 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 263 g263 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1732) h  -- d = 1732: 3 | 20344073+1, 56643329+1
    rw [show (5:ℕ) ^ 1732 = (5 ^ 200) ^ 8 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g20344073 : 20344073 ∈ P := S7 20344073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20344073 (by norm_num))
    have g56643329 : 56643329 ∈ P := S7 56643329 lp_56643329 (by norm_num) (hnz (by norm_num)) (R 56643329 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20344073 g20344073 56643329 g56643329 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1756) h  -- d = 1756: 3^2 | 17+1
    rw [show (5:ℕ) ^ 1756 = (5 ^ 200) ^ 8 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11378881 : 11378881 ∈ P := S7 11378881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11378881 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11378881 g11378881 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1796) h  -- d = 1796: 3 | 3593+1, 14369+1
    rw [show (5:ℕ) ^ 1796 = (5 ^ 200) ^ 8 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 8 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3593 : 3593 ∈ P := S7 3593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3593 (by norm_num))
    have g14369 : 14369 ∈ P := S7 14369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14369 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3593 g3593 14369 g14369 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1844) h  -- d = 1844: 3 | 5557817+1, 132329+1
    rw [show (5:ℕ) ^ 1844 = (5 ^ 200) ^ 9 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5557817 : 5557817 ∈ P := S7 5557817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5557817 (by norm_num))
    have g132329 : 132329 ∈ P := S1 132329 (by norm_num) (by norm_num) (hnz (by norm_num)) 5557817 g5557817 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5557817 g5557817 132329 g132329 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1868) h  -- d = 1868: 3 | 2234129+1, 74471+1
    rw [show (5:ℕ) ^ 1868 = (5 ^ 200) ^ 9 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2234129 : 2234129 ∈ P := S7 2234129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2234129 (by norm_num))
    have g74471 : 74471 ∈ P := S1 74471 (by norm_num) (by norm_num) (hnz (by norm_num)) 2234129 g2234129 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2234129 g2234129 74471 g74471 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1916) h  -- d = 1916: 3^2 | 3833+1
    rw [show (5:ℕ) ^ 1916 = (5 ^ 200) ^ 9 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3833 : 3833 ∈ P := S7 3833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3833 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3833 g3833 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1964) h  -- d = 1964: 3 | 310313+1, 51719+1
    rw [show (5:ℕ) ^ 1964 = (5 ^ 200) ^ 9 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 9 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g310313 : 310313 ∈ P := S7 310313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 310313 (by norm_num))
    have g51719 : 51719 ∈ P := S1 51719 (by norm_num) (by norm_num) (hnz (by norm_num)) 310313 g310313 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 310313 g310313 51719 g51719 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2036) h  -- d = 2036: 3 | 4073+1, 297257+1
    rw [show (5:ℕ) ^ 2036 = (5 ^ 200) ^ 10 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4073 : 4073 ∈ P := S7 4073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4073 (by norm_num))
    have g297257 : 297257 ∈ P := S7 297257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 297257 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4073 g4073 297257 g297257 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2084) h  -- d = 2084: 3^2 | 103862393+1
    rw [show (5:ℕ) ^ 2084 = (5 ^ 200) ^ 10 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g103862393 : 103862393 ∈ P := S7 103862393 lp_103862393 (by norm_num) (hnz (by norm_num)) (R 103862393 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 103862393 g103862393 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2092) h  -- d = 2092: 3^2 | 8369+1
    rw [show (5:ℕ) ^ 2092 = (5 ^ 200) ^ 10 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g8369 : 8369 ∈ P := S7 8369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8369 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8369 g8369 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2164) h  -- d = 2164: 7^2 | 25969+1
    rw [show (5:ℕ) ^ 2164 = (5 ^ 200) ^ 10 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g25969 : 25969 ∈ P := S7 25969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25969 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 25969 g25969 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2228) h  -- d = 2228: 3 | 4457+1, 743+1
    rw [show (5:ℕ) ^ 2228 = (5 ^ 200) ^ 11 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4457 : 4457 ∈ P := S7 4457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4457 (by norm_num))
    have g743 : 743 ∈ P := S1 743 (by norm_num) (by norm_num) (hnz (by norm_num)) 4457 g4457 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4457 g4457 743 g743 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2284) h  -- d = 2284: 3^2 | 4787+1
    rw [show (5:ℕ) ^ 2284 = (5 ^ 200) ^ 11 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g256812961 : 256812961 ∈ P := S7 256812961 lp_256812961 (by norm_num) (hnz (by norm_num)) (R 256812961 (by norm_num))
    have g18343783 : 18343783 ∈ P := S1 18343783 (by norm_num) (by norm_num) (hnz (by norm_num)) 256812961 g256812961 (by norm_num)
    have g4787 : 4787 ∈ P := S1 4787 (by norm_num) (by norm_num) (hnz (by norm_num)) 18343783 g18343783 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4787 g4787 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2308) h  -- d = 2308: 3^2 | 50777+1
    rw [show (5:ℕ) ^ 2308 = (5 ^ 200) ^ 11 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g50777 : 50777 ∈ P := S7 50777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50777 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 50777 g50777 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2396) h  -- d = 2396: 3^2 | 17+1
    rw [show (5:ℕ) ^ 2396 = (5 ^ 200) ^ 11 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 11 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4793 : 4793 ∈ P := S7 4793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4793 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 4793 g4793 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

theorem w5_v2_2 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({2452, 2476, 2524, 2564, 2636, 2644, 2708, 2732, 2804, 2908, 2932, 2956, 2972, 3028, 3044, 3092, 3188, 3236, 3244, 3284, 3292, 3308, 3356, 3412, 3428} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2452) h  -- d = 2452: 3^2 | 9410777+1
    rw [show (5:ℕ) ^ 2452 = (5 ^ 200) ^ 12 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9410777 : 9410777 ∈ P := S7 9410777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9410777 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9410777 g9410777 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2476) h  -- d = 2476: 3^2 | 809+1
    rw [show (5:ℕ) ^ 2476 = (5 ^ 200) ^ 12 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g163417 : 163417 ∈ P := S7 163417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163417 (by norm_num))
    have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 163417 g163417 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 809 g809 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2524) h  -- d = 2524: 3 | 11+1, 88799+1
    rw [show (5:ℕ) ^ 2524 = (5 ^ 200) ^ 12 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1953577 : 1953577 ∈ P := S7 1953577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1953577 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1953577 g1953577 (by norm_num)
    have g88799 : 88799 ∈ P := S1 88799 (by norm_num) (by norm_num) (hnz (by norm_num)) 1953577 g1953577 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 88799 g88799 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2564) h  -- d = 2564: 7^2 | 97+1
    rw [show (5:ℕ) ^ 2564 = (5 ^ 200) ^ 12 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 12 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g35897 : 35897 ∈ P := S7 35897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35897 (by norm_num))
    have g193 : 193 ∈ P := S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 35897 g35897 (by norm_num)
    have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2636) h  -- d = 2636: 3^2 | 5273+1
    rw [show (5:ℕ) ^ 2636 = (5 ^ 200) ^ 13 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5273 : 5273 ∈ P := S7 5273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5273 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5273 g5273 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2644) h  -- d = 2644: 3 | 11+1, 47+1
    rw [show (5:ℕ) ^ 2644 = (5 ^ 200) ^ 13 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g310918537 : 310918537 ∈ P := S7 310918537 lp_310918537 (by norm_num) (hnz (by norm_num)) (R 310918537 (by norm_num))
    have g1033 : 1033 ∈ P := S1 1033 (by norm_num) (by norm_num) (hnz (by norm_num)) 310918537 g310918537 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1033 g1033 (by norm_num)
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 1033 g1033 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 47 g47 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2708) h  -- d = 2708: 3^2 | 5417+1
    rw [show (5:ℕ) ^ 2708 = (5 ^ 200) ^ 13 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5417 : 5417 ∈ P := S7 5417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5417 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5417 g5417 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2732) h  -- d = 2732: 3^2 | 22069097+1
    rw [show (5:ℕ) ^ 2732 = (5 ^ 200) ^ 13 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 13 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g22069097 : 22069097 ∈ P := S7 22069097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22069097 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22069097 g22069097 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2804) h  -- d = 2804: 3^2 | 753939521+1
    rw [show (5:ℕ) ^ 2804 = (5 ^ 200) ^ 14 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g753939521 : 753939521 ∈ P := S7 753939521 lp_753939521 (by norm_num) (hnz (by norm_num)) (R 753939521 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 753939521 g753939521 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2908) h  -- d = 2908: 11^2 | 174481+1
    rw [show (5:ℕ) ^ 2908 = (5 ^ 200) ^ 14 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g174481 : 174481 ∈ P := S7 174481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174481 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 174481 g174481 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2932) h  -- d = 2932: 3^2 | 4049+1
    rw [show (5:ℕ) ^ 2932 = (5 ^ 200) ^ 14 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g170057 : 170057 ∈ P := S7 170057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 170057 (by norm_num))
    have g4049 : 4049 ∈ P := S1 4049 (by norm_num) (by norm_num) (hnz (by norm_num)) 170057 g170057 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4049 g4049 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2956) h  -- d = 2956: 7^2 | 17737+1
    rw [show (5:ℕ) ^ 2956 = (5 ^ 200) ^ 14 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17737 : 17737 ∈ P := S7 17737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17737 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 17737 g17737 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2972) h  -- d = 2972: 31 | 61+1, 619+1
    rw [show (5:ℕ) ^ 2972 = (5 ^ 200) ^ 14 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 14 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g171971809 : 171971809 ∈ P := S7 171971809 lp_171971809 (by norm_num) (hnz (by norm_num)) (R 171971809 (by norm_num))
    have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 171971809 g171971809 (by norm_num)
    have g281921 : 281921 ∈ P := S1 281921 (by norm_num) (by norm_num) (hnz (by norm_num)) 171971809 g171971809 (by norm_num)
    have g2473 : 2473 ∈ P := S1 2473 (by norm_num) (by norm_num) (hnz (by norm_num)) 281921 g281921 (by norm_num)
    have g1237 : 1237 ∈ P := S1 1237 (by norm_num) (by norm_num) (hnz (by norm_num)) 2473 g2473 (by norm_num)
    have g619 : 619 ∈ P := S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 1237 g1237 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 61 g61 619 g619 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3028) h  -- d = 3028: 3 | 11+1, 101+1
    rw [show (5:ℕ) ^ 3028 = (5 ^ 200) ^ 15 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g308857 : 308857 ∈ P := S7 308857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 308857 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 308857 g308857 (by norm_num)
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 308857 g308857 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 101 g101 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3044) h  -- d = 3044: 3^2 | 243521+1
    rw [show (5:ℕ) ^ 3044 = (5 ^ 200) ^ 15 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g243521 : 243521 ∈ P := S7 243521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 243521 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 243521 g243521 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3092) h  -- d = 3092: 3^2 | 3048713+1
    rw [show (5:ℕ) ^ 3092 = (5 ^ 200) ^ 15 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3048713 : 3048713 ∈ P := S7 3048713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3048713 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3048713 g3048713 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3188) h  -- d = 3188: 3^2 | 69287993+1
    rw [show (5:ℕ) ^ 3188 = (5 ^ 200) ^ 15 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g69287993 : 69287993 ∈ P := S7 69287993 lp_69287993 (by norm_num) (hnz (by norm_num)) (R 69287993 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 69287993 g69287993 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3236) h  -- d = 3236: 79 | 5455897+1, 157+1
    rw [show (5:ℕ) ^ 3236 = (5 ^ 200) ^ 16 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5455897 : 5455897 ∈ P := S7 5455897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5455897 (by norm_num))
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 5455897 g5455897 157 g157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3244) h  -- d = 3244: 3^2 | 304937+1
    rw [show (5:ℕ) ^ 3244 = (5 ^ 200) ^ 16 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g304937 : 304937 ∈ P := S7 304937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 304937 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 304937 g304937 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3284) h  -- d = 3284: 3 | 11+1, 2687+1
    rw [show (5:ℕ) ^ 3284 = (5 ^ 200) ^ 16 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g59113 : 59113 ∈ P := S7 59113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59113 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 59113 g59113 (by norm_num)
    have g2687 : 2687 ∈ P := S1 2687 (by norm_num) (by norm_num) (hnz (by norm_num)) 59113 g59113 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 2687 g2687 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3292) h  -- d = 3292: 3 | 11+1, 947+1
    rw [show (5:ℕ) ^ 3292 = (5 ^ 200) ^ 16 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g243028609 : 243028609 ∈ P := S7 243028609 lp_243028609 (by norm_num) (hnz (by norm_num)) (R 243028609 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 243028609 g243028609 (by norm_num)
    have g947 : 947 ∈ P := S1 947 (by norm_num) (by norm_num) (hnz (by norm_num)) 243028609 g243028609 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 947 g947 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3308) h  -- d = 3308: 3 | 66161+1, 11027+1
    rw [show (5:ℕ) ^ 3308 = (5 ^ 200) ^ 16 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g66161 : 66161 ∈ P := S7 66161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 66161 (by norm_num))
    have g11027 : 11027 ∈ P := S1 11027 (by norm_num) (by norm_num) (hnz (by norm_num)) 66161 g66161 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 66161 g66161 11027 g11027 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3356) h  -- d = 3356: 3^2 | 179+1
    rw [show (5:ℕ) ^ 3356 = (5 ^ 200) ^ 16 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 16 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g26849 : 26849 ∈ P := S7 26849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26849 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 26849 g26849 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3412) h  -- d = 3412: 3^2 | 1835657+1
    rw [show (5:ℕ) ^ 3412 = (5 ^ 200) ^ 17 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1835657 : 1835657 ∈ P := S7 1835657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1835657 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1835657 g1835657 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3428) h  -- d = 3428: 3^2 | 6857+1
    rw [show (5:ℕ) ^ 3428 = (5 ^ 200) ^ 17 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6857 : 6857 ∈ P := S7 6857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6857 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6857 g6857 (by norm_num)

theorem w5_v2_3 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({3452, 3508, 3524, 3548, 3644, 3676, 3716, 3748, 3788, 3868, 3908, 3932, 3964, 3988, 4036, 4124, 4156, 4244, 4276, 4364, 4372, 4388, 4412, 4492, 4516} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3452) h  -- d = 3452: 7 | 3457+1, 13+1
    rw [show (5:ℕ) ^ 3452 = (5 ^ 200) ^ 17 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9548233 : 9548233 ∈ P := S7 9548233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9548233 (by norm_num))
    have g3457 : 3457 ∈ P := S1 3457 (by norm_num) (by norm_num) (hnz (by norm_num)) 9548233 g9548233 (by norm_num)
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3457 g3457 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3457 g3457 13 g13 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3508) h  -- d = 3508: 3 | 11+1, 83+1
    rw [show (5:ℕ) ^ 3508 = (5 ^ 200) ^ 17 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g72552457 : 72552457 ∈ P := S7 72552457 lp_72552457 (by norm_num) (hnz (by norm_num)) (R 72552457 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 72552457 g72552457 (by norm_num)
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 72552457 g72552457 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3524) h  -- d = 3524: 3 | 11+1, 1373+1
    rw [show (5:ℕ) ^ 3524 = (5 ^ 200) ^ 17 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g211441 : 211441 ∈ P := S7 211441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 211441 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 211441 g211441 (by norm_num)
    have g1373 : 1373 ∈ P := S1 1373 (by norm_num) (by norm_num) (hnz (by norm_num)) 211441 g211441 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 1373 g1373 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3548) h  -- d = 3548: 3^2 | 219977+1
    rw [show (5:ℕ) ^ 3548 = (5 ^ 200) ^ 17 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 17 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g219977 : 219977 ∈ P := S7 219977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 219977 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 219977 g219977 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3644) h  -- d = 3644: 3^2 | 925577+1
    rw [show (5:ℕ) ^ 3644 = (5 ^ 200) ^ 18 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g925577 : 925577 ∈ P := S7 925577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 925577 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 925577 g925577 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3676) h  -- d = 3676: 3^2 | 913066937+1
    rw [show (5:ℕ) ^ 3676 = (5 ^ 200) ^ 18 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g913066937 : 913066937 ∈ P := S7 913066937 lp_913066937 (by norm_num) (hnz (by norm_num)) (R 913066937 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 913066937 g913066937 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3716) h  -- d = 3716: 3^2 | 7433+1
    rw [show (5:ℕ) ^ 3716 = (5 ^ 200) ^ 18 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7433 : 7433 ∈ P := S7 7433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7433 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7433 g7433 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3748) h  -- d = 3748: 3^2 | 17+1
    rw [show (5:ℕ) ^ 3748 = (5 ^ 200) ^ 18 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g652153 : 652153 ∈ P := S7 652153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 652153 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 652153 g652153 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3788) h  -- d = 3788: 3^2 | 7577+1
    rw [show (5:ℕ) ^ 3788 = (5 ^ 200) ^ 18 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 18 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7577 : 7577 ∈ P := S7 7577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7577 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7577 g7577 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3868) h  -- d = 3868: 3 | 33504617+1, 797729+1
    rw [show (5:ℕ) ^ 3868 = (5 ^ 200) ^ 19 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g33504617 : 33504617 ∈ P := S7 33504617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33504617 (by norm_num))
    have g797729 : 797729 ∈ P := S1 797729 (by norm_num) (by norm_num) (hnz (by norm_num)) 33504617 g33504617 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33504617 g33504617 797729 g797729 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3908) h  -- d = 3908: 3 | 7817+1, 11+1
    rw [show (5:ℕ) ^ 3908 = (5 ^ 200) ^ 19 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7817 : 7817 ∈ P := S7 7817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7817 (by norm_num))
    have g140689 : 140689 ∈ P := S7 140689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 140689 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 140689 g140689 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7817 g7817 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3932) h  -- d = 3932: 3^2 | 3617441+1
    rw [show (5:ℕ) ^ 3932 = (5 ^ 200) ^ 19 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3617441 : 3617441 ∈ P := S7 3617441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3617441 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3617441 g3617441 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3964) h  -- d = 3964: 3^2 | 9719729+1
    rw [show (5:ℕ) ^ 3964 = (5 ^ 200) ^ 19 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9719729 : 9719729 ∈ P := S7 9719729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9719729 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9719729 g9719729 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3988) h  -- d = 3988: 3^2 | 135593+1
    rw [show (5:ℕ) ^ 3988 = (5 ^ 200) ^ 19 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 19 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g135593 : 135593 ∈ P := S7 135593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135593 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 135593 g135593 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4036) h  -- d = 4036: 3^2 | 88793+1
    rw [show (5:ℕ) ^ 4036 = (5 ^ 200) ^ 20 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g88793 : 88793 ∈ P := S7 88793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 88793 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 88793 g88793 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4124) h  -- d = 4124: 7 | 9229513+1, 937+1
    rw [show (5:ℕ) ^ 4124 = (5 ^ 200) ^ 20 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9229513 : 9229513 ∈ P := S7 9229513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9229513 (by norm_num))
    have g659251 : 659251 ∈ P := S1 659251 (by norm_num) (by norm_num) (hnz (by norm_num)) 9229513 g9229513 (by norm_num)
    have g14983 : 14983 ∈ P := S1 14983 (by norm_num) (by norm_num) (hnz (by norm_num)) 659251 g659251 (by norm_num)
    have g1873 : 1873 ∈ P := S1 1873 (by norm_num) (by norm_num) (hnz (by norm_num)) 14983 g14983 (by norm_num)
    have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 1873 g1873 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 9229513 g9229513 937 g937 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4156) h  -- d = 4156: 7^2 | 91433+1
    rw [show (5:ℕ) ^ 4156 = (5 ^ 200) ^ 20 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 20 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g91433 : 91433 ∈ P := S7 91433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 91433 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 91433 g91433 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4244) h  -- d = 4244: 3^2 | 1709+1
    rw [show (5:ℕ) ^ 4244 = (5 ^ 200) ^ 21 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g509281 : 509281 ∈ P := S7 509281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 509281 (by norm_num))
    have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 509281 g509281 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1709 g1709 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4276) h  -- d = 4276: 3 | 59+1, 761+1
    rw [show (5:ℕ) ^ 4276 = (5 ^ 200) ^ 21 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g179593 : 179593 ∈ P := S7 179593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 179593 (by norm_num))
    have g89797 : 89797 ∈ P := S1 89797 (by norm_num) (by norm_num) (hnz (by norm_num)) 179593 g179593 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 89797 g89797 (by norm_num)
    have g761 : 761 ∈ P := S1 761 (by norm_num) (by norm_num) (hnz (by norm_num)) 89797 g89797 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 761 g761 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4364) h  -- d = 4364: 3^2 | 87281+1
    rw [show (5:ℕ) ^ 4364 = (5 ^ 200) ^ 21 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g87281 : 87281 ∈ P := S7 87281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87281 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 87281 g87281 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4372) h  -- d = 4372: 3 | 17489+1, 29895737+1
    rw [show (5:ℕ) ^ 4372 = (5 ^ 200) ^ 21 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17489 : 17489 ∈ P := S7 17489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17489 (by norm_num))
    have g29895737 : 29895737 ∈ P := S7 29895737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29895737 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17489 g17489 29895737 g29895737 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4388) h  -- d = 4388: 3^2 | 17+1
    rw [show (5:ℕ) ^ 4388 = (5 ^ 200) ^ 21 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 21 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g209834161 : 209834161 ∈ P := S7 209834161 lp_209834161 (by norm_num) (hnz (by norm_num)) (R 209834161 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 209834161 g209834161 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4412) h  -- d = 4412: 3 | 88241+1, 11+1
    rw [show (5:ℕ) ^ 4412 = (5 ^ 200) ^ 22 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g88241 : 88241 ∈ P := S7 88241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 88241 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 88241 g88241 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 88241 g88241 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4492) h  -- d = 4492: 3^2 | 2416697+1
    rw [show (5:ℕ) ^ 4492 = (5 ^ 200) ^ 22 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2416697 : 2416697 ∈ P := S7 2416697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2416697 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2416697 g2416697 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4516) h  -- d = 4516: 3^2 | 3703121+1
    rw [show (5:ℕ) ^ 4516 = (5 ^ 200) ^ 22 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 22 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3703121 : 3703121 ∈ P := S7 3703121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3703121 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3703121 g3703121 (by norm_num)

theorem w5_v2_4 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({4604, 4612, 4748, 4852, 4868, 4916, 4924, 4996, 5036, 5108, 5116, 5132, 5156, 5228, 5276, 5308, 5468, 5492, 5636, 5692, 5708, 5716, 5732, 5756, 5804} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4604) h  -- d = 4604: 3^2 | 17+1
    rw [show (5:ℕ) ^ 4604 = (5 ^ 200) ^ 23 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g55249 : 55249 ∈ P := S7 55249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55249 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 55249 g55249 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4612) h  -- d = 4612: 3^2 | 267497+1
    rw [show (5:ℕ) ^ 4612 = (5 ^ 200) ^ 23 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g267497 : 267497 ∈ P := S7 267497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 267497 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 267497 g267497 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4748) h  -- d = 4748: 3^2 | 1583+1
    rw [show (5:ℕ) ^ 4748 = (5 ^ 200) ^ 23 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 23 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9497 : 9497 ∈ P := S7 9497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9497 (by norm_num))
    have g1583 : 1583 ∈ P := S1 1583 (by norm_num) (by norm_num) (hnz (by norm_num)) 9497 g9497 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1583 g1583 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4852) h  -- d = 4852: 79 | 6783097+1, 157+1
    rw [show (5:ℕ) ^ 4852 = (5 ^ 200) ^ 24 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6783097 : 6783097 ∈ P := S7 6783097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6783097 (by norm_num))
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 6783097 g6783097 157 g157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4868) h  -- d = 4868: 3^2 | 885977+1
    rw [show (5:ℕ) ^ 4868 = (5 ^ 200) ^ 24 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g885977 : 885977 ∈ P := S7 885977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 885977 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 885977 g885977 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4916) h  -- d = 4916: 3 | 9833+1, 11+1
    rw [show (5:ℕ) ^ 4916 = (5 ^ 200) ^ 24 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9833 : 9833 ∈ P := S7 9833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9833 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9833 g9833 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9833 g9833 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4924) h  -- d = 4924: 3^2 | 449+1
    rw [show (5:ℕ) ^ 4924 = (5 ^ 200) ^ 24 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g295441 : 295441 ∈ P := S7 295441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 295441 (by norm_num))
    have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 295441 g295441 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4996) h  -- d = 4996: 3^2 | 4396481+1
    rw [show (5:ℕ) ^ 4996 = (5 ^ 200) ^ 24 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 24 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4396481 : 4396481 ∈ P := S7 4396481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4396481 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4396481 g4396481 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5036) h  -- d = 5036: 79 | 40289+1, 157+1
    rw [show (5:ℕ) ^ 5036 = (5 ^ 200) ^ 25 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g40289 : 40289 ∈ P := S7 40289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40289 (by norm_num))
    have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
    exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 40289 g40289 157 g157 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5108) h  -- d = 5108: 3^2 | 990953+1
    rw [show (5:ℕ) ^ 5108 = (5 ^ 200) ^ 25 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g990953 : 990953 ∈ P := S7 990953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 990953 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 990953 g990953 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5116) h  -- d = 5116: 3^2 | 17+1
    rw [show (5:ℕ) ^ 5116 = (5 ^ 200) ^ 25 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1749673 : 1749673 ∈ P := S7 1749673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1749673 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1749673 g1749673 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5132) h  -- d = 5132: 3^2 | 131399729+1
    rw [show (5:ℕ) ^ 5132 = (5 ^ 200) ^ 25 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g131399729 : 131399729 ∈ P := S7 131399729 lp_131399729 (by norm_num) (hnz (by norm_num)) (R 131399729 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 131399729 g131399729 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5156) h  -- d = 5156: 3^2 | 10313+1
    rw [show (5:ℕ) ^ 5156 = (5 ^ 200) ^ 25 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g10313 : 10313 ∈ P := S7 10313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10313 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10313 g10313 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5228) h  -- d = 5228: 3^2 | 10457+1
    rw [show (5:ℕ) ^ 5228 = (5 ^ 200) ^ 26 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g10457 : 10457 ∈ P := S7 10457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10457 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10457 g10457 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5276) h  -- d = 5276: 3 | 311+1, 201209+1
    rw [show (5:ℕ) ^ 5276 = (5 ^ 200) ^ 26 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g250303993 : 250303993 ∈ P := S7 250303993 lp_250303993 (by norm_num) (hnz (by norm_num)) (R 250303993 (by norm_num))
    have g125151997 : 125151997 ∈ P := S1 125151997 lp_125151997 (by norm_num) (hnz (by norm_num)) 250303993 g250303993 (by norm_num)
    have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 125151997 g125151997 (by norm_num)
    have g201209 : 201209 ∈ P := S1 201209 (by norm_num) (by norm_num) (hnz (by norm_num)) 125151997 g125151997 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 201209 g201209 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5308) h  -- d = 5308: 3^2 | 14862401+1
    rw [show (5:ℕ) ^ 5308 = (5 ^ 200) ^ 26 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 26 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g14862401 : 14862401 ∈ P := S7 14862401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14862401 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14862401 g14862401 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5468) h  -- d = 5468: 3^2 | 4899329+1
    rw [show (5:ℕ) ^ 5468 = (5 ^ 200) ^ 27 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 27 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4899329 : 4899329 ∈ P := S7 4899329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4899329 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4899329 g4899329 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5492) h  -- d = 5492: 3 | 11+1, 107201+1
    rw [show (5:ℕ) ^ 5492 = (5 ^ 200) ^ 27 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 27 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g16508953 : 16508953 ∈ P := S7 16508953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16508953 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16508953 g16508953 (by norm_num)
    have g107201 : 107201 ∈ P := S1 107201 (by norm_num) (by norm_num) (hnz (by norm_num)) 16508953 g16508953 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 107201 g107201 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5636) h  -- d = 5636: 3 | 11273+1, 47+1
    rw [show (5:ℕ) ^ 5636 = (5 ^ 200) ^ 28 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11273 : 11273 ∈ P := S7 11273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11273 (by norm_num))
    have g1879 : 1879 ∈ P := S1 1879 (by norm_num) (by norm_num) (hnz (by norm_num)) 11273 g11273 (by norm_num)
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 1879 g1879 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11273 g11273 47 g47 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5692) h  -- d = 5692: 7 | 83+1, 1399+1
    rw [show (5:ℕ) ^ 5692 = (5 ^ 200) ^ 28 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1161169 : 1161169 ∈ P := S7 1161169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1161169 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161169 g1161169 (by norm_num)
    have g1399 : 1399 ∈ P := S1 1399 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161169 g1161169 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 1399 g1399 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5708) h  -- d = 5708: 3^2 | 53+1
    rw [show (5:ℕ) ^ 5708 = (5 ^ 200) ^ 28 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g114161 : 114161 ∈ P := S7 114161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114161 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 114161 g114161 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5716) h  -- d = 5716: 3 | 11+1, 41+1
    rw [show (5:ℕ) ^ 5716 = (5 ^ 200) ^ 28 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g388230721 : 388230721 ∈ P := S7 388230721 lp_388230721 (by norm_num) (hnz (by norm_num)) (R 388230721 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 388230721 g388230721 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 388230721 g388230721 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5732) h  -- d = 5732: 3 | 23+1, 2243+1
    rw [show (5:ℕ) ^ 5732 = (5 ^ 200) ^ 28 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g103177 : 103177 ∈ P := S7 103177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103177 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 103177 g103177 (by norm_num)
    have g2243 : 2243 ∈ P := S1 2243 (by norm_num) (by norm_num) (hnz (by norm_num)) 103177 g103177 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 2243 g2243 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5756) h  -- d = 5756: 3 | 46049+1, 11+1
    rw [show (5:ℕ) ^ 5756 = (5 ^ 200) ^ 28 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 28 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g46049 : 46049 ∈ P := S7 46049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46049 (by norm_num))
    have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 46049 g46049 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 46049 g46049 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5804) h  -- d = 5804: 3^2 | 429497+1
    rw [show (5:ℕ) ^ 5804 = (5 ^ 200) ^ 29 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g429497 : 429497 ∈ P := S7 429497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 429497 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 429497 g429497 (by norm_num)

theorem w5_v2_5 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({5812, 5924, 5948, 5956, 5996, 6044, 6212, 6236, 6316, 6332, 6388, 6436, 6476, 6484, 6508, 6548, 6668, 6772, 6796, 6884, 6892, 6932, 6964, 7012, 7148} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5812) h  -- d = 5812: 3^2 | 113957+1
    rw [show (5:ℕ) ^ 5812 = (5 ^ 200) ^ 29 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6381577 : 6381577 ∈ P := S7 6381577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6381577 (by norm_num))
    have g455827 : 455827 ∈ P := S1 455827 (by norm_num) (by norm_num) (hnz (by norm_num)) 6381577 g6381577 (by norm_num)
    have g113957 : 113957 ∈ P := S1 113957 (by norm_num) (by norm_num) (hnz (by norm_num)) 455827 g455827 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 113957 g113957 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5924) h  -- d = 5924: 3^2 | 7109+1
    rw [show (5:ℕ) ^ 5924 = (5 ^ 200) ^ 29 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g71089 : 71089 ∈ P := S7 71089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 71089 (by norm_num))
    have g7109 : 7109 ∈ P := S1 7109 (by norm_num) (by norm_num) (hnz (by norm_num)) 71089 g71089 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7109 g7109 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5948) h  -- d = 5948: 3^2 | 11897+1
    rw [show (5:ℕ) ^ 5948 = (5 ^ 200) ^ 29 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11897 : 11897 ∈ P := S7 11897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11897 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11897 g11897 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5956) h  -- d = 5956: 3 | 29+1, 227+1
    rw [show (5:ℕ) ^ 5956 = (5 ^ 200) ^ 29 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g250153 : 250153 ∈ P := S7 250153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 250153 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 250153 g250153 (by norm_num)
    have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 250153 g250153 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 227 g227 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5996) h  -- d = 5996: 3 | 257+1, 11+1
    rw [show (5:ℕ) ^ 5996 = (5 ^ 200) ^ 29 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 29 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g35977 : 35977 ∈ P := S7 35977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35977 (by norm_num))
    have g17989 : 17989 ∈ P := S1 17989 (by norm_num) (by norm_num) (hnz (by norm_num)) 35977 g35977 (by norm_num)
    have g257 : 257 ∈ P := S1 257 (by norm_num) (by norm_num) (hnz (by norm_num)) 17989 g17989 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6044) h  -- d = 6044: 313 | 5^6044+1, 12384157+1
    rw [show (5:ℕ) ^ 6044 = (5 ^ 200) ^ 30 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 30 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24768313 : 24768313 ∈ P := S7 24768313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24768313 (by norm_num))
    have g12384157 : 12384157 ∈ P := S1 12384157 (by norm_num) (by norm_num) (hnz (by norm_num)) 24768313 g24768313 (by norm_num)
    exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num)) 12384157 g12384157 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6212) h  -- d = 6212: 3 | 12833993+1, 2138999+1
    rw [show (5:ℕ) ^ 6212 = (5 ^ 200) ^ 31 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 31 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12833993 : 12833993 ∈ P := S7 12833993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12833993 (by norm_num))
    have g2138999 : 2138999 ∈ P := S1 2138999 (by norm_num) (by norm_num) (hnz (by norm_num)) 12833993 g12833993 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12833993 g12833993 2138999 g2138999 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6236) h  -- d = 6236: 3^2 | 12473+1
    rw [show (5:ℕ) ^ 6236 = (5 ^ 200) ^ 31 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 31 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12473 : 12473 ∈ P := S7 12473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12473 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12473 g12473 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6316) h  -- d = 6316: 3 | 839+1, 11+1
    rw [show (5:ℕ) ^ 6316 = (5 ^ 200) ^ 31 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 31 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9019249 : 9019249 ∈ P := S7 9019249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9019249 (by norm_num))
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 9019249 g9019249 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 9019249 g9019249 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 839 g839 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6332) h  -- d = 6332: 11^2 | 37993+1
    rw [show (5:ℕ) ^ 6332 = (5 ^ 200) ^ 31 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 31 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g37993 : 37993 ∈ P := S7 37993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37993 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 37993 g37993 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6388) h  -- d = 6388: 3^2 | 17771417+1
    rw [show (5:ℕ) ^ 6388 = (5 ^ 200) ^ 31 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 31 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17771417 : 17771417 ∈ P := S7 17771417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17771417 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17771417 g17771417 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6436) h  -- d = 6436: 3 | 29103593+1, 51230561+1
    rw [show (5:ℕ) ^ 6436 = (5 ^ 200) ^ 32 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 32 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g29103593 : 29103593 ∈ P := S7 29103593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29103593 (by norm_num))
    have g51230561 : 51230561 ∈ P := S7 51230561 lp_51230561 (by norm_num) (hnz (by norm_num)) (R 51230561 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29103593 g29103593 51230561 g51230561 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6476) h  -- d = 6476: 3^2 | 17+1
    rw [show (5:ℕ) ^ 6476 = (5 ^ 200) ^ 32 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 32 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12953 : 12953 ∈ P := S7 12953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12953 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 12953 g12953 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6484) h  -- d = 6484: 3 | 23+1, 11+1
    rw [show (5:ℕ) ^ 6484 = (5 ^ 200) ^ 32 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 32 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5524369 : 5524369 ∈ P := S7 5524369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5524369 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 5524369 g5524369 (by norm_num)
    have g24019 : 24019 ∈ P := S1 24019 (by norm_num) (by norm_num) (hnz (by norm_num)) 5524369 g5524369 (by norm_num)
    have g1201 : 1201 ∈ P := S1 1201 (by norm_num) (by norm_num) (hnz (by norm_num)) 24019 g24019 (by norm_num)
    have g601 : 601 ∈ P := S1 601 (by norm_num) (by norm_num) (hnz (by norm_num)) 1201 g1201 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 601 g601 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6508) h  -- d = 6508: 3^2 | 11584241+1
    rw [show (5:ℕ) ^ 6508 = (5 ^ 200) ^ 32 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 32 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11584241 : 11584241 ∈ P := S7 11584241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11584241 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11584241 g11584241 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6548) h  -- d = 6548: 3^2 | 3617+1
    rw [show (5:ℕ) ^ 6548 = (5 ^ 200) ^ 32 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 32 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g759569 : 759569 ∈ P := S7 759569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 759569 (by norm_num))
    have g3617 : 3617 ∈ P := S1 3617 (by norm_num) (by norm_num) (hnz (by norm_num)) 759569 g759569 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3617 g3617 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6668) h  -- d = 6668: 3^2 | 13337+1
    rw [show (5:ℕ) ^ 6668 = (5 ^ 200) ^ 33 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 33 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g13337 : 13337 ∈ P := S7 13337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13337 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13337 g13337 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6772) h  -- d = 6772: 3^2 | 88157897+1
    rw [show (5:ℕ) ^ 6772 = (5 ^ 200) ^ 33 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 33 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g88157897 : 88157897 ∈ P := S7 88157897 lp_88157897 (by norm_num) (hnz (by norm_num)) (R 88157897 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 88157897 g88157897 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6796) h  -- d = 6796: 3^2 | 3761+1
    rw [show (5:ℕ) ^ 6796 = (5 ^ 200) ^ 33 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 33 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g111603913 : 111603913 ∈ P := S7 111603913 lp_111603913 (by norm_num) (hnz (by norm_num)) (R 111603913 (by norm_num))
    have g3761 : 3761 ∈ P := S1 3761 (by norm_num) (by norm_num) (hnz (by norm_num)) 111603913 g111603913 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3761 g3761 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6884) h  -- d = 6884: 3 | 11+1, 47+1
    rw [show (5:ℕ) ^ 6884 = (5 ^ 200) ^ 34 * 5 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 34 * 5 ^ 84 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g82609 : 82609 ∈ P := S7 82609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82609 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 82609 g82609 (by norm_num)
    have g751 : 751 ∈ P := S1 751 (by norm_num) (by norm_num) (hnz (by norm_num)) 82609 g82609 (by norm_num)
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 751 g751 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 47 g47 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6892) h  -- d = 6892: 3^2 | 17+1
    rw [show (5:ℕ) ^ 6892 = (5 ^ 200) ^ 34 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 34 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g50077273 : 50077273 ∈ P := S7 50077273 lp_50077273 (by norm_num) (hnz (by norm_num)) (R 50077273 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 50077273 g50077273 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6932) h  -- d = 6932: 3 | 138641+1, 970481+1
    rw [show (5:ℕ) ^ 6932 = (5 ^ 200) ^ 34 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 34 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g138641 : 138641 ∈ P := S7 138641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 138641 (by norm_num))
    have g970481 : 970481 ∈ P := S7 970481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 970481 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 138641 g138641 970481 g970481 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 6964) h  -- d = 6964: 3^2 | 233+1
    rw [show (5:ℕ) ^ 6964 = (5 ^ 200) ^ 34 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 34 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g125353 : 125353 ∈ P := S7 125353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125353 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 125353 g125353 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7012) h  -- d = 7012: 3^2 | 869489+1
    rw [show (5:ℕ) ^ 7012 = (5 ^ 200) ^ 35 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 35 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g869489 : 869489 ∈ P := S7 869489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 869489 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 869489 g869489 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7148) h  -- d = 7148: 3^2 | 53+1
    rw [show (5:ℕ) ^ 7148 = (5 ^ 200) ^ 35 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 35 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24031577 : 24031577 ∈ P := S7 24031577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24031577 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 24031577 g24031577 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)

theorem w5_v2_6 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({7204, 7292, 7324, 7388, 7444, 7508, 7516, 7652, 7732, 7796, 7804, 7892, 7916, 7972, 7996, 8012, 8108, 8116, 8156, 8212, 8276, 8332, 8452, 8516, 8524} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7204) h  -- d = 7204: 3 | 34564793+1, 11+1
    rw [show (5:ℕ) ^ 7204 = (5 ^ 200) ^ 36 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 36 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g34564793 : 34564793 ∈ P := S7 34564793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34564793 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 34564793 g34564793 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34564793 g34564793 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7292) h  -- d = 7292: 3 | 131+1, 167+1
    rw [show (5:ℕ) ^ 7292 = (5 ^ 200) ^ 36 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 36 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g43753 : 43753 ∈ P := S7 43753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43753 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 43753 g43753 (by norm_num)
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 43753 g43753 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 167 g167 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7324) h  -- d = 7324: 3^2 | 3500873+1
    rw [show (5:ℕ) ^ 7324 = (5 ^ 200) ^ 36 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 36 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3500873 : 3500873 ∈ P := S7 3500873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3500873 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3500873 g3500873 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7388) h  -- d = 7388: 3 | 11096777+1, 11+1
    rw [show (5:ℕ) ^ 7388 = (5 ^ 200) ^ 36 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 36 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11096777 : 11096777 ∈ P := S7 11096777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11096777 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 11096777 g11096777 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11096777 g11096777 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7444) h  -- d = 7444: 3^2 | 2530961+1
    rw [show (5:ℕ) ^ 7444 = (5 ^ 200) ^ 37 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 37 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2530961 : 2530961 ∈ P := S7 2530961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2530961 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2530961 g2530961 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7508) h  -- d = 7508: 313 | 5^7508+1, 2503+1
    rw [show (5:ℕ) ^ 7508 = (5 ^ 200) ^ 37 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 37 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g15017 : 15017 ∈ P := S7 15017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15017 (by norm_num))
    have g2503 : 2503 ∈ P := S1 2503 (by norm_num) (by norm_num) (hnz (by norm_num)) 15017 g15017 (by norm_num)
    exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num)) 2503 g2503 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7516) h  -- d = 7516: 3^2 | 6478793+1
    rw [show (5:ℕ) ^ 7516 = (5 ^ 200) ^ 37 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 37 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g6478793 : 6478793 ∈ P := S7 6478793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6478793 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6478793 g6478793 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7652) h  -- d = 7652: 3^2 | 17+1
    rw [show (5:ℕ) ^ 7652 = (5 ^ 200) ^ 38 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 38 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g642769 : 642769 ∈ P := S7 642769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 642769 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 642769 g642769 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7732) h  -- d = 7732: 3^2 | 53+1
    rw [show (5:ℕ) ^ 7732 = (5 ^ 200) ^ 38 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 38 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g139177 : 139177 ∈ P := S7 139177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139177 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 139177 g139177 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7796) h  -- d = 7796: 3 | 670457+1, 141746873+1
    rw [show (5:ℕ) ^ 7796 = (5 ^ 200) ^ 38 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 38 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g670457 : 670457 ∈ P := S7 670457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 670457 (by norm_num))
    have g141746873 : 141746873 ∈ P := S7 141746873 lp_141746873 (by norm_num) (hnz (by norm_num)) (R 141746873 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 670457 g670457 141746873 g141746873 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7804) h  -- d = 7804: 3^2 | 17+1
    rw [show (5:ℕ) ^ 7804 = (5 ^ 200) ^ 39 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 39 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g780401 : 780401 ∈ P := S7 780401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 780401 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 780401 g780401 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7892) h  -- d = 7892: 3^2 | 51749+1
    rw [show (5:ℕ) ^ 7892 = (5 ^ 200) ^ 39 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 39 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7244857 : 7244857 ∈ P := S7 7244857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7244857 (by norm_num))
    have g3622429 : 3622429 ∈ P := S1 3622429 (by norm_num) (by norm_num) (hnz (by norm_num)) 7244857 g7244857 (by norm_num)
    have g51749 : 51749 ∈ P := S1 51749 (by norm_num) (by norm_num) (hnz (by norm_num)) 3622429 g3622429 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 51749 g51749 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7916) h  -- d = 7916: 3^2 | 17+1
    rw [show (5:ℕ) ^ 7916 = (5 ^ 200) ^ 39 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 39 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g205817 : 205817 ∈ P := S7 205817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 205817 (by norm_num))
    have g34303 : 34303 ∈ P := S1 34303 (by norm_num) (by norm_num) (hnz (by norm_num)) 205817 g205817 (by norm_num)
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 34303 g34303 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7972) h  -- d = 7972: 3^2 | 196956233+1
    rw [show (5:ℕ) ^ 7972 = (5 ^ 200) ^ 39 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 39 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g196956233 : 196956233 ∈ P := S7 196956233 lp_196956233 (by norm_num) (hnz (by norm_num)) (R 196956233 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 196956233 g196956233 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7996) h  -- d = 7996: 3 | 23+1, 149+1
    rw [show (5:ℕ) ^ 7996 = (5 ^ 200) ^ 39 * 5 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 39 * 5 ^ 196 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g47977 : 47977 ∈ P := S7 47977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47977 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 47977 g47977 (by norm_num)
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 47977 g47977 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 149 g149 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8012) h  -- d = 8012: 3^2 | 53+1
    rw [show (5:ℕ) ^ 8012 = (5 ^ 200) ^ 40 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 40 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1602401 : 1602401 ∈ P := S7 1602401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1602401 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 1602401 g1602401 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8108) h  -- d = 8108: 3^2 | 16217+1
    rw [show (5:ℕ) ^ 8108 = (5 ^ 200) ^ 40 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 40 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g16217 : 16217 ∈ P := S7 16217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16217 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16217 g16217 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8116) h  -- d = 8116: 3^2 | 9430793+1
    rw [show (5:ℕ) ^ 8116 = (5 ^ 200) ^ 40 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 40 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g9430793 : 9430793 ∈ P := S7 9430793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9430793 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9430793 g9430793 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8156) h  -- d = 8156: 7^2 | 15512713+1
    rw [show (5:ℕ) ^ 8156 = (5 ^ 200) ^ 40 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 40 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g15512713 : 15512713 ∈ P := S7 15512713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15512713 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 15512713 g15512713 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8212) h  -- d = 8212: 19^2 | 3974609+1
    rw [show (5:ℕ) ^ 8212 = (5 ^ 200) ^ 41 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 41 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g3974609 : 3974609 ∈ P := S7 3974609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3974609 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3974609 g3974609 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8276) h  -- d = 8276: 3^2 | 89+1
    rw [show (5:ℕ) ^ 8276 = (5 ^ 200) ^ 41 * 5 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 41 * 5 ^ 76 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g16553 : 16553 ∈ P := S7 16553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16553 (by norm_num))
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 16553 g16553 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8332) h  -- d = 8332: 3 | 33329+1, 11+1
    rw [show (5:ℕ) ^ 8332 = (5 ^ 200) ^ 41 * 5 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 41 * 5 ^ 132 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g33329 : 33329 ∈ P := S7 33329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33329 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 33329 g33329 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33329 g33329 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8452) h  -- d = 8452: 7^2 | 33809+1
    rw [show (5:ℕ) ^ 8452 = (5 ^ 200) ^ 42 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 42 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g33809 : 33809 ∈ P := S7 33809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33809 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 33809 g33809 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8516) h  -- d = 8516: 3^2 | 17+1
    rw [show (5:ℕ) ^ 8516 = (5 ^ 200) ^ 42 * 5 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 42 * 5 ^ 116 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17033 : 17033 ∈ P := S7 17033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17033 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17033 g17033 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8524) h  -- d = 8524: 3 | 11+1, 29+1
    rw [show (5:ℕ) ^ 8524 = (5 ^ 200) ^ 42 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 42 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4705249 : 4705249 ∈ P := S7 4705249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4705249 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4705249 g4705249 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4705249 g4705249 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem w5_v2_7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({8548, 8572, 8612, 8828, 8852, 8972, 9148, 9172, 9188, 9236, 9356, 9364, 9388, 9404, 9508, 9524, 9556, 9644, 9668, 9692, 9748, 9788, 9868, 9892, 10012} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8548) h  -- d = 8548: 3 | 136769+1, 47+1
    rw [show (5:ℕ) ^ 8548 = (5 ^ 200) ^ 42 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 42 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g136769 : 136769 ∈ P := S7 136769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 136769 (by norm_num))
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 136769 g136769 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 136769 g136769 47 g47 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8572) h  -- d = 8572: 3 | 1181+1, 2417+1
    rw [show (5:ℕ) ^ 8572 = (5 ^ 200) ^ 42 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 42 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g5708953 : 5708953 ∈ P := S7 5708953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5708953 (by norm_num))
    have g1181 : 1181 ∈ P := S1 1181 (by norm_num) (by norm_num) (hnz (by norm_num)) 5708953 g5708953 (by norm_num)
    have g2417 : 2417 ∈ P := S1 2417 (by norm_num) (by norm_num) (hnz (by norm_num)) 5708953 g5708953 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1181 g1181 2417 g2417 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8612) h  -- d = 8612: 7 | 51673+1, 181+1
    rw [show (5:ℕ) ^ 8612 = (5 ^ 200) ^ 43 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 43 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g51673 : 51673 ∈ P := S7 51673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51673 (by norm_num))
    have g5373889 : 5373889 ∈ P := S7 5373889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5373889 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 5373889 g5373889 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 51673 g51673 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8828) h  -- d = 8828: 3^2 | 17657+1
    rw [show (5:ℕ) ^ 8828 = (5 ^ 200) ^ 44 * 5 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 44 * 5 ^ 28 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17657 : 17657 ∈ P := S7 17657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17657 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17657 g17657 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8852) h  -- d = 8852: 3^2 | 1239281+1
    rw [show (5:ℕ) ^ 8852 = (5 ^ 200) ^ 44 * 5 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 44 * 5 ^ 52 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1239281 : 1239281 ∈ P := S7 1239281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1239281 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1239281 g1239281 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8972) h  -- d = 8972: 3^2 | 179441+1
    rw [show (5:ℕ) ^ 8972 = (5 ^ 200) ^ 44 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 44 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g179441 : 179441 ∈ P := S7 179441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 179441 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 179441 g179441 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9148) h  -- d = 9148: 3 | 914801+1, 3110321+1
    rw [show (5:ℕ) ^ 9148 = (5 ^ 200) ^ 45 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 45 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g914801 : 914801 ∈ P := S7 914801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 914801 (by norm_num))
    have g3110321 : 3110321 ∈ P := S7 3110321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3110321 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 914801 g914801 3110321 g3110321 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9172) h  -- d = 9172: 3^2 | 17+1
    rw [show (5:ℕ) ^ 9172 = (5 ^ 200) ^ 45 * 5 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 45 * 5 ^ 172 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g531977 : 531977 ∈ P := S7 531977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 531977 (by norm_num))
    have g88663 : 88663 ∈ P := S1 88663 (by norm_num) (by norm_num) (hnz (by norm_num)) 531977 g531977 (by norm_num)
    have g11083 : 11083 ∈ P := S1 11083 (by norm_num) (by norm_num) (hnz (by norm_num)) 88663 g88663 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 11083 g11083 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9188) h  -- d = 9188: 3^2 | 183761+1
    rw [show (5:ℕ) ^ 9188 = (5 ^ 200) ^ 45 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 45 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g183761 : 183761 ∈ P := S7 183761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183761 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 183761 g183761 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9236) h  -- d = 9236: 3 | 137+1, 587+1
    rw [show (5:ℕ) ^ 9236 = (5 ^ 200) ^ 46 * 5 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 46 * 5 ^ 36 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g60957601 : 60957601 ∈ P := S7 60957601 lp_60957601 (by norm_num) (hnz (by norm_num)) (R 60957601 (by norm_num))
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 60957601 g60957601 (by norm_num)
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 60957601 g60957601 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 587 g587 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9356) h  -- d = 9356: 3 | 18713+1, 4116641+1
    rw [show (5:ℕ) ^ 9356 = (5 ^ 200) ^ 46 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 46 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g18713 : 18713 ∈ P := S7 18713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18713 (by norm_num))
    have g4116641 : 4116641 ∈ P := S7 4116641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4116641 (by norm_num))
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18713 g18713 4116641 g4116641 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9364) h  -- d = 9364: 3^2 | 1583+1
    rw [show (5:ℕ) ^ 9364 = (5 ^ 200) ^ 46 * 5 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 46 * 5 ^ 164 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g85399681 : 85399681 ∈ P := S7 85399681 lp_85399681 (by norm_num) (hnz (by norm_num)) (R 85399681 (by norm_num))
    have g42699841 : 42699841 ∈ P := S1 42699841 (by norm_num) (by norm_num) (hnz (by norm_num)) 85399681 g85399681 (by norm_num)
    have g1583 : 1583 ∈ P := S1 1583 (by norm_num) (by norm_num) (hnz (by norm_num)) 42699841 g42699841 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1583 g1583 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9388) h  -- d = 9388: 3^2 | 150209+1
    rw [show (5:ℕ) ^ 9388 = (5 ^ 200) ^ 46 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 46 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g150209 : 150209 ∈ P := S7 150209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 150209 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 150209 g150209 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9404) h  -- d = 9404: 3^2 | 12544937+1
    rw [show (5:ℕ) ^ 9404 = (5 ^ 200) ^ 47 * 5 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 47 * 5 ^ 4 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12544937 : 12544937 ∈ P := S7 12544937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12544937 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12544937 g12544937 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9508) h  -- d = 9508: 3^2 | 7226081+1
    rw [show (5:ℕ) ^ 9508 = (5 ^ 200) ^ 47 * 5 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 47 * 5 ^ 108 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g7226081 : 7226081 ∈ P := S7 7226081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7226081 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7226081 g7226081 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9524) h  -- d = 9524: 3 | 24133817+1, 4022303+1
    rw [show (5:ℕ) ^ 9524 = (5 ^ 200) ^ 47 * 5 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 47 * 5 ^ 124 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g24133817 : 24133817 ∈ P := S7 24133817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24133817 (by norm_num))
    have g4022303 : 4022303 ∈ P := S1 4022303 (by norm_num) (by norm_num) (hnz (by norm_num)) 24133817 g24133817 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 24133817 g24133817 4022303 g4022303 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9556) h  -- d = 9556: 3^2 | 267569+1
    rw [show (5:ℕ) ^ 9556 = (5 ^ 200) ^ 47 * 5 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 47 * 5 ^ 156 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g267569 : 267569 ∈ P := S7 267569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 267569 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 267569 g267569 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9644) h  -- d = 9644: 3^2 | 4822001+1
    rw [show (5:ℕ) ^ 9644 = (5 ^ 200) ^ 48 * 5 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 48 * 5 ^ 44 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g4822001 : 4822001 ∈ P := S7 4822001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4822001 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4822001 g4822001 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9668) h  -- d = 9668: 3^2 | 11040857+1
    rw [show (5:ℕ) ^ 9668 = (5 ^ 200) ^ 48 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 48 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g11040857 : 11040857 ∈ P := S7 11040857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11040857 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11040857 g11040857 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9692) h  -- d = 9692: 3^2 | 71+1
    rw [show (5:ℕ) ^ 9692 = (5 ^ 200) ^ 48 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 48 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g34367833 : 34367833 ∈ P := S7 34367833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34367833 (by norm_num))
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 34367833 g34367833 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9748) h  -- d = 9748: 17^2 | 577+1
    rw [show (5:ℕ) ^ 9748 = (5 ^ 200) ^ 48 * 5 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 48 * 5 ^ 148 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g214457 : 214457 ∈ P := S7 214457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214457 (by norm_num))
    have g1153 : 1153 ∈ P := S1 1153 (by norm_num) (by norm_num) (hnz (by norm_num)) 214457 g214457 (by norm_num)
    have g577 : 577 ∈ P := S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1153 g1153 (by norm_num)
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9788) h  -- d = 9788: 313 | 5^9788+1, 1585657+1
    rw [show (5:ℕ) ^ 9788 = (5 ^ 200) ^ 48 * 5 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 48 * 5 ^ 188 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1585657 : 1585657 ∈ P := S7 1585657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1585657 (by norm_num))
    exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313 (by norm_num)) 1585657 g1585657 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9868) h  -- d = 9868: 3 | 960511649+1, 11+1
    rw [show (5:ℕ) ^ 9868 = (5 ^ 200) ^ 49 * 5 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 49 * 5 ^ 68 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g960511649 : 960511649 ∈ P := S7 960511649 lp_960511649 (by norm_num) (hnz (by norm_num)) (R 960511649 (by norm_num))
    have g414457 : 414457 ∈ P := S7 414457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 414457 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 414457 g414457 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 960511649 g960511649 11 g11 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 9892) h  -- d = 9892: 3 | 39569+1, 1319+1
    rw [show (5:ℕ) ^ 9892 = (5 ^ 200) ^ 49 * 5 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 49 * 5 ^ 92 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g39569 : 39569 ∈ P := S7 39569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39569 (by norm_num))
    have g1319 : 1319 ∈ P := S1 1319 (by norm_num) (by norm_num) (hnz (by norm_num)) 39569 g39569 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 39569 g39569 1319 g1319 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 10012) h  -- d = 10012: 3 | 659+1, 12101+1
    rw [show (5:ℕ) ^ 10012 = (5 ^ 200) ^ 50 * 5 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 50 * 5 ^ 12 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g31898233 : 31898233 ∈ P := S7 31898233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31898233 (by norm_num))
    have g15949117 : 15949117 ∈ P := S1 15949117 (by norm_num) (by norm_num) (hnz (by norm_num)) 31898233 g31898233 (by norm_num)
    have g659 : 659 ∈ P := S1 659 (by norm_num) (by norm_num) (hnz (by norm_num)) 15949117 g15949117 (by norm_num)
    have g12101 : 12101 ∈ P := S1 12101 (by norm_num) (by norm_num) (hnz (by norm_num)) 15949117 g15949117 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 659 g659 12101 g12101 (by norm_num) (by norm_num)) (by norm_num)

theorem w5_v3_0 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({2048, 3072, 5120, 7168, 8192, 11264, 13312, 20480, 23552, 29696, 31744, 32768, 37888} : Finset ℕ),
      e % (2 * d) ≠ d := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2048) h  -- d = 2048: 3^2 | 1503233+1
    rw [show (5:ℕ) ^ 2048 = (5 ^ 200) ^ 10 * 5 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 10 * 5 ^ 48 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g1503233 : 1503233 ∈ P := S7 1503233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1503233 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1503233 g1503233 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 3072) h  -- d = 3072: 3 | 1229+1, 41+1
    rw [show (5:ℕ) ^ 3072 = (5 ^ 200) ^ 15 * 5 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 15 * 5 ^ 72 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12289 : 12289 ∈ P := S7 12289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12289 (by norm_num))
    have g1229 : 1229 ∈ P := S1 1229 (by norm_num) (by norm_num) (hnz (by norm_num)) 12289 g12289 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1229 g1229 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1229 g1229 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 5120) h  -- d = 5120: 3 | 40961+1, 6827+1
    rw [show (5:ℕ) ^ 5120 = (5 ^ 200) ^ 25 * 5 ^ 120 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 25 * 5 ^ 120 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g40961 : 40961 ∈ P := S7 40961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40961 (by norm_num))
    have g6827 : 6827 ∈ P := S1 6827 (by norm_num) (by norm_num) (hnz (by norm_num)) 40961 g40961 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 40961 g40961 6827 g6827 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 7168) h  -- d = 7168: 3 | 114689+1, 239+1
    rw [show (5:ℕ) ^ 7168 = (5 ^ 200) ^ 35 * 5 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 35 * 5 ^ 168 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g114689 : 114689 ∈ P := S7 114689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114689 (by norm_num))
    have g3823 : 3823 ∈ P := S1 3823 (by norm_num) (by norm_num) (hnz (by norm_num)) 114689 g114689 (by norm_num)
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 3823 g3823 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 114689 g114689 239 g239 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 8192) h  -- d = 8192: 3 | 163841+1, 47+1
    rw [show (5:ℕ) ^ 8192 = (5 ^ 200) ^ 40 * 5 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 40 * 5 ^ 192 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g163841 : 163841 ∈ P := S7 163841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163841 (by norm_num))
    have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 163841 g163841 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 163841 g163841 47 g47 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 11264) h  -- d = 11264: 3 | 173+1, 293+1
    rw [show (5:ℕ) ^ 11264 = (5 ^ 200) ^ 56 * 5 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 56 * 5 ^ 64 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g202753 : 202753 ∈ P := S7 202753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 202753 (by norm_num))
    have g101377 : 101377 ∈ P := S1 101377 (by norm_num) (by norm_num) (hnz (by norm_num)) 202753 g202753 (by norm_num)
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 101377 g101377 (by norm_num)
    have g293 : 293 ∈ P := S1 293 (by norm_num) (by norm_num) (hnz (by norm_num)) 101377 g101377 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 293 g293 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 13312) h  -- d = 13312: 3 | 2209793+1, 743+1
    rw [show (5:ℕ) ^ 13312 = (5 ^ 200) ^ 66 * 5 ^ 112 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 66 * 5 ^ 112 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g2209793 : 2209793 ∈ P := S7 2209793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2209793 (by norm_num))
    have g319489 : 319489 ∈ P := S7 319489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 319489 (by norm_num))
    have g743 : 743 ∈ P := S1 743 (by norm_num) (by norm_num) (hnz (by norm_num)) 319489 g319489 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2209793 g2209793 743 g743 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 20480) h  -- d = 20480: 3^2 | 12451841+1
    rw [show (5:ℕ) ^ 20480 = (5 ^ 200) ^ 102 * 5 ^ 80 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 102 * 5 ^ 80 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g12451841 : 12451841 ∈ P := S7 12451841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12451841 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12451841 g12451841 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 23552) h  -- d = 23552: 3^2 | 17+1
    rw [show (5:ℕ) ^ 23552 = (5 ^ 200) ^ 117 * 5 ^ 152 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 117 * 5 ^ 152 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g308060161 : 308060161 ∈ P := S7 308060161 lp_308060161 (by norm_num) (hnz (by norm_num)) (R 308060161 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 308060161 g308060161 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 29696) h  -- d = 29696: 3^2 | 521+1
    rw [show (5:ℕ) ^ 29696 = (5 ^ 200) ^ 148 * 5 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 148 * 5 ^ 96 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g59393 : 59393 ∈ P := S7 59393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59393 (by norm_num))
    have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 59393 g59393 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 31744) h  -- d = 31744: 3 | 117452801+1, 83+1
    rw [show (5:ℕ) ^ 31744 = (5 ^ 200) ^ 158 * 5 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 158 * 5 ^ 144 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g117452801 : 117452801 ∈ P := S7 117452801 lp_117452801 (by norm_num) (hnz (by norm_num)) (R 117452801 (by norm_num))
    have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 117452801 g117452801 (by norm_num)
    exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 117452801 g117452801 83 g83 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 32768) h  -- d = 32768: 3^2 | 65537+1
    rw [show (5:ℕ) ^ 32768 = (5 ^ 200) ^ 163 * 5 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 163 * 5 ^ 168 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g65537 : 65537 ∈ P := S7 65537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65537 (by norm_num))
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 65537 g65537 (by norm_num)
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 37888) h  -- d = 37888: 3^2 | 17+1
    rw [show (5:ℕ) ^ 37888 = (5 ^ 200) ^ 189 * 5 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ 1 + (5 ^ 200) ^ 189 * 5 ^ 88 → x ∣ 1 + 5 ^ e := fun x hx => hx.trans hd
    have g17276929 : 17276929 ∈ P := S7 17276929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17276929 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 17276929 g17276929 (by norm_num)
    exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

theorem w5_sieve1 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ (({298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694} : Finset ℕ) ∪
      ({734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154} : Finset ℕ) ∪
      ({1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774} : Finset ℕ) ∪
      ({1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434} : Finset ℕ) ∪
      ({2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062} : Finset ℕ) ∪
      ({3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754} : Finset ℕ) ∪
      ({3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474} : Finset ℕ) ∪
      ({4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114} : Finset ℕ) ∪
      ({5182, 5234, 5266, 5314} : Finset ℕ)),
      e % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact w5_v1_0 hP E d h
  · exact w5_v1_1 hP E d h
  · exact w5_v1_2 hP E d h
  · exact w5_v1_3 hP E d h
  · exact w5_v1_4 hP E d h
  · exact w5_v1_5 hP E d h
  · exact w5_v1_6 hP E d h
  · exact w5_v1_7 hP E d h
  · exact w5_v1_8 hP E d h

theorem w5_sieve2 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ (({292, 356, 388, 428, 436, 524, 548, 604, 652, 692, 716, 724, 772, 916, 932, 956, 964, 1004, 1076, 1084, 1124, 1132, 1172, 1244, 1252} : Finset ℕ) ∪
      ({1268, 1324, 1388, 1396, 1436, 1492, 1588, 1604, 1676, 1724, 1732, 1756, 1796, 1844, 1868, 1916, 1964, 2036, 2084, 2092, 2164, 2228, 2284, 2308, 2396} : Finset ℕ) ∪
      ({2452, 2476, 2524, 2564, 2636, 2644, 2708, 2732, 2804, 2908, 2932, 2956, 2972, 3028, 3044, 3092, 3188, 3236, 3244, 3284, 3292, 3308, 3356, 3412, 3428} : Finset ℕ) ∪
      ({3452, 3508, 3524, 3548, 3644, 3676, 3716, 3748, 3788, 3868, 3908, 3932, 3964, 3988, 4036, 4124, 4156, 4244, 4276, 4364, 4372, 4388, 4412, 4492, 4516} : Finset ℕ) ∪
      ({4604, 4612, 4748, 4852, 4868, 4916, 4924, 4996, 5036, 5108, 5116, 5132, 5156, 5228, 5276, 5308, 5468, 5492, 5636, 5692, 5708, 5716, 5732, 5756, 5804} : Finset ℕ) ∪
      ({5812, 5924, 5948, 5956, 5996, 6044, 6212, 6236, 6316, 6332, 6388, 6436, 6476, 6484, 6508, 6548, 6668, 6772, 6796, 6884, 6892, 6932, 6964, 7012, 7148} : Finset ℕ) ∪
      ({7204, 7292, 7324, 7388, 7444, 7508, 7516, 7652, 7732, 7796, 7804, 7892, 7916, 7972, 7996, 8012, 8108, 8116, 8156, 8212, 8276, 8332, 8452, 8516, 8524} : Finset ℕ) ∪
      ({8548, 8572, 8612, 8828, 8852, 8972, 9148, 9172, 9188, 9236, 9356, 9364, 9388, 9404, 9508, 9524, 9556, 9644, 9668, 9692, 9748, 9788, 9868, 9892, 10012} : Finset ℕ)),
      e % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact w5_v2_0 hP E d h
  · exact w5_v2_1 hP E d h
  · exact w5_v2_2 hP E d h
  · exact w5_v2_3 hP E d h
  · exact w5_v2_4 hP E d h
  · exact w5_v2_5 hP E d h
  · exact w5_v2_6 hP E d h
  · exact w5_v2_7 hP E d h

theorem w5_sieve3 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ (({2048, 3072, 5120, 7168, 8192, 11264, 13312, 20480, 23552, 29696, 31744, 32768, 37888} : Finset ℕ)),
      e % (2 * d) ≠ d := by
  intro d hd
  exact w5_v3_0 hP E d hd

-- Section 2. The step.
-- The parent's classes 8, ..., 256 and the class 512 leave v2(e) = 1, v2(e) = 2 or 1024 | e.
theorem w5_step {e k : ℕ} (h : e % k = 0) (h2 : e % (2 * k) ≠ k) : e % (2 * k) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [show k * (s + s) = 2 * k * s by ring]
    exact Nat.mul_mod_right _ _
  · exfalso
    apply h2
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    rw [show k * (2 * s + 1) = k + 2 * k * s by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

theorem w5_classes {e : ℕ} (hev : Even e) (s8 : e % (2 * 8) ≠ 8) (s16 : e % (2 * 16) ≠ 16)
    (s32 : e % (2 * 32) ≠ 32) (s64 : e % (2 * 64) ≠ 64) (s128 : e % (2 * 128) ≠ 128)
    (s256 : e % (2 * 256) ≠ 256) (s512 : e % (2 * 512) ≠ 512) :
    e % 4 = 2 ∨ e % 8 = 4 ∨ e % 1024 = 0 := by
  have a2 : e % 2 = 0 := Nat.even_iff.mp hev
  by_cases c4 : e % (2 * 2) = 2
  · exact Or.inl c4
  have a4 := w5_step a2 c4
  by_cases c8 : e % (2 * 4) = 4
  · exact Or.inr (Or.inl c8)
  have a8 := w5_step a4 c8
  exact Or.inr (Or.inr (w5_step (w5_step (w5_step (w5_step (w5_step (w5_step
    (w5_step a8 s8) s16) s32) s64) s128) s256) s512))

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h hS hN hev sv hodd a147 hR => ?_⟩
  obtain ⟨hP, _, E⟩ := setup h hS
  have t1 := w5_sieve1 hP E
  have t2 := w5_sieve2 hP E
  have t3 := w5_sieve3 hP E
  have t512 := w5_c512 hP E
  have s8 := sv 8 (by norm_num) (by norm_num) (by norm_num)
  have s16 := sv 16 (by norm_num) (by norm_num) (by norm_num)
  have s32 := sv 32 (by norm_num) (by norm_num) (by norm_num)
  have s64 := sv 64 (by norm_num) (by norm_num) (by norm_num)
  have s128 := sv 128 (by norm_num) (by norm_num) (by norm_num)
  have s256 := sv 256 (by norm_num) (by norm_num) (by norm_num)
  have hk := w5_classes hev s8 s16 s32 s64 s128 s256 t512
  rcases hk with k | k | k
  · exact (h1 n h hS hN hev sv hodd a147 hR k t1).trans (le_max_left _ _)
  · exact (h2 n h hS hN hev sv hodd a147 hR k t2).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 n h hS hN hev sv hodd a147 hR k t3).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
